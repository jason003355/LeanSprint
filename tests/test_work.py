"""Exercise the local work queue with independent clients to one growing scan."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import sweep
import work


class Shared(unittest.TestCase):
    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(directory.name)
        self.folder = Path("out")
        self.folder.mkdir()
        self.source = "theorem unsolved (p : Prop) : p := by sorry\n"

    def announce(self, module, parents=(), *, skipped=0, errors=0):
        path = Path(module)
        path.with_suffix(".lean").write_text(self.source, encoding="utf-8")
        row = dict(module=module, complete=False, source_sha256=sweep.digest(self.source),
                   positions=1, remaining=1, errors=errors, skipped=skipped)
        sweep.write(self.folder / path.with_suffix(".plan.json"), {})
        sweep.write(self.folder / path.with_suffix(".goals.json"),
                    dict(row, pending=[dict(line=1, column=39, goal="p : Prop\n⊢ p")],
                         rejected=[], facts=[]))
        with (self.folder / "stream.jsonl").open("a", encoding="utf-8") as f:
            print(json.dumps(dict(entry=row, waiting_on=list(parents), live="group")), file=f)

    def test_parallel_reservations_and_releases(self):
        self.announce("Base")
        self.announce("Later", ["Base"])
        self.announce("Last", ["Later"])
        first = work.run(self.folder, worker="one")
        self.assertTrue(first["partial"])
        self.assertEqual(first["assignment"]["module"], "Base")
        with ThreadPoolExecutor(max_workers=8) as clients:
            assignments = list(clients.map(lambda i: work.run(self.folder, worker=f"w{i}"), range(8)))
        actual = [a["assignment"]["module"] for a in assignments if a["assignment"]]
        self.assertCountEqual(actual, ["Later", "Last"])
        self.assertEqual(work.run(self.folder, worker="one")["assignment"], first["assignment"])
        released = first["assignment"]["ticket"]
        work.run(self.folder, release=released)
        fresh = work.run(self.folder, worker="new")["assignment"]
        self.assertNotEqual(fresh["ticket"], released)
        self.assertEqual(fresh["module"], "Base")
        with self.assertRaisesRegex(ValueError, "Stale"):
            work.save_results(self.folder, "group", released, {"Base": {"row": {"module": "Base"}}})
        self.announce("Extra")
        self.assertEqual(work.run(self.folder, worker="last")["assignment"]["module"], "Extra")
        self.assertEqual(work.run(self.folder)["open_positions"], 4)
        with self.assertRaisesRegex(ValueError, "original project"):
            with work.transaction(self.folder, "different"):
                self.fail()

    def test_wait_for_first_work_then_release(self):
        sleeps = []

        def produce(_):
            sleeps.append(1)
            if len(sleeps) == 1:
                self.announce("Base")
            elif len(sleeps) == 2:
                # Another client can hand off a ticket during the wait.
                work.run(self.folder, release=first["assignment"]["ticket"])
            else:
                self.fail("Did not observe the new work")

        with patch("work.time.sleep", side_effect=produce):
            first = work.run(self.folder, worker="first", wait=10)
            second = work.run(self.folder, worker="second", wait=10)
        self.assertEqual(second["assignment"]["module"], "Base")
        self.assertNotEqual(first["assignment"]["ticket"], second["assignment"]["ticket"])
        self.assertEqual(len(sleeps), 2)

    def test_wait_never_resubmits_or_blocks_closed_scan(self):
        self.announce("Base")
        flag = dict(remaining=0, complete=True, submitted=1, module="Base")
        with patch("work.submit", return_value=("one", 1, flag)) as submit:
            with patch("work.time.sleep", side_effect=lambda _: self.announce("Next")):
                claim = work.run(self.folder, worker="other")
                reply = work.run(self.folder, submit_ticket="once", edits={"1": "by rfl"}, wait=3)
            submit.assert_called_once()
            self.assertEqual(reply["last"], flag)
            self.assertEqual(reply["assignment"]["module"], "Next")
        report, status = work.brief.progress(self.folder)
        sweep.write(self.folder / "summary.json", report)
        sweep.write(self.folder / "port.json", status)
        with patch("work.time.sleep", side_effect=AssertionError("scan closed")):
            done = work.run(self.folder, worker="last", wait=20)
            self.assertIsNone(done["assignment"])
            self.assertFalse(done["partial"])
        self.assertEqual(claim["assignment"]["module"], "Base")
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            work.run(self.folder, wait=10)

    def test_grouped_claims_are_exclusive_and_paged(self):
        for mod in ("First", "Second", "Third", "Fourth", "Fifth"):
            self.announce(mod)
        first = work.run(self.folder, worker="a", group=3, limit=2, source=True)
        claim = first["assignment"]
        self.assertEqual(claim["modules"], ["First", "Second"])
        self.assertEqual(len(first["packet"]["modules"]), 2)
        self.assertEqual(first["packet"]["modules"][0]["source"], [dict(line=1, text=self.source)])
        second = work.run(self.folder, worker="b", group=4)
        self.assertEqual(second["assignment"]["modules"], ["Third", "Fourth", "Fifth"])
        with self.assertRaisesRegex(ValueError, "assigned module"):
            work.run(self.folder, submit_ticket=claim["ticket"], edits={"Fifth": {"1": "by simp"}})
        self.assertEqual(work.run(self.folder, worker="a")["assignment"], claim)
        with self.assertRaisesRegex(ValueError, "Unexpected"):
            work.save_results(self.folder, "group", claim["ticket"], {
                "First": {"row": {"module": "First", "complete": True}},
                "Third": {"row": {"module": "Third", "complete": True}}})
        self.assertEqual(work.run(self.folder, worker="a")["assignment"], claim)
        work.run(self.folder, release=claim["ticket"])
        self.assertEqual(work.run(self.folder, worker="c")["assignment"]["module"], "First")
        with self.assertRaisesRegex(ValueError, "size"):
            work.run(self.folder, worker="d", group=65)

    def test_skips_problems_and_refuses_stale_assignments(self):
        self.announce("Incomplete", skipped=1)
        self.announce("Error", errors=1)
        data = work.run(self.folder, worker="writer")
        self.assertIsNone(data["assignment"])
        self.assertEqual(data["inspect"], ["Incomplete", "Error"])
        self.announce("Changed")
        Path("Changed.lean").write_text(self.source + "-- new\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Refresh"):
            work.run(self.folder, worker="writer")
        with self.assertRaisesRegex(ValueError, "checked work"):
            work.run(self.folder, export=Path("empty"))
        self.assertFalse(Path("empty").exists())


if __name__ == "__main__":
    unittest.main()
