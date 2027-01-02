import concurrent.futures
import json
import os
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"scripts"))
import coach


class CoachTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name)/"试验"/"goals.sqlite3"
        mocked = patch.object(coach, "dbpath", return_value=self.path)
        mocked.start()
        self.addCleanup(mocked.stop)

    def obs(self, tactic="rfl", kind="error", ctx="same", goal="n : ℕ\n⊢ n + 0 = n"):
        return coach.observe("M", "M.t", ctx, goal,
                             [dict(tactic=tactic, status=kind, detail="application type mismatch")])

    def test_duplicate_does_not_count_twice(self):
        self.assertEqual(self.obs()["route"], "inspect")
        duplicate = self.obs()
        self.assertEqual(duplicate["failed_batches"], 1)
        self.assertTrue(duplicate["repeated"])
        self.assertEqual(duplicate["route"], "replan")
        self.assertEqual(self.obs("simp")["failed_batches"], 2)
        self.assertEqual(self.obs("omega")["category"], "type")
        self.assertIn("counterexample", self.obs("linarith")["next_step"])
        self.assertEqual(self.obs("exact h","solved")["route"], "verify")
        self.assertEqual(len(coach.history("M", "M.t")), 5)

    def test_context_change_resets_avoid(self):
        self.obs()
        r = self.obs("assumption", ctx="different")
        self.assertTrue(r["context_changed"])
        self.assertEqual(r["avoid"], ["assumption"])
        self.assertEqual(self.obs("test", goal="x : ℕ\n⊢ x = x")["failed_batches"], 1)
        self.assertEqual(coach.history("Other", "M.t"), [])
        with self.assertRaises(ValueError):
            coach.history("M","M.t",0)

    def test_pivot_keeps_initial_result_and_never_accepts_a_file(self):
        args = dict(track="M.t", tactics=["simp"], modules=["M"], pivot=True)
        def first():
            return dict(goal="⊢ 1 = 1", trials=[dict(status="open", detail="unsolved")])
        def probe(codes):
            self.assertNotIn("simp", codes)
            return dict(goal="⊢ 1 = 1", trial_runs=len(codes),
                        trials=[dict(status="solved" if x=="rfl" else "open") for x in codes])
        self.assertNotIn("pivot",coach.guide(args, first(), "ctx", probe))
        data=coach.guide(args, first(), "ctx", probe)
        self.assertEqual(data["pivot"]["progress"]["route"], "verify")
        self.assertEqual(data["trials"][0]["status"], "open")
        self.assertNotIn("ok",data)

    def test_argument_notes_and_missing_premises_are_advisory(self):
        a = dict(tactic="apply h", status="open", detail="remaining goal")
        args = ("M", "M.t", "fixed", "⊢ P")
        first = coach.observe(*args, [a])
        revised = coach.observe(*args, [a], approach="condition on history", need="positive probability")
        self.assertEqual(first["failed_batches"], revised["failed_batches"])
        self.assertEqual(revised["category"], "premise")
        self.assertEqual(revised["suspected_premises"], ["positive probability"])
        again = coach.observe(*args, [dict(a, tactic="refine h ?_")], approach="condition on history")
        self.assertEqual(again["failed_approaches"], ["condition on history"])
        self.assertIn("Change the argument", again["next_step"])
        self.assertEqual(coach.history("M", "M.t")[1]["evidence"][0]["need"], "positive probability")
        solved = coach.observe(*args, [dict(a, tactic="exact new", status="solved")])
        self.assertEqual(solved["route"], "verify")
        self.assertFalse(solved["suspected_premises"])
        self.assertFalse(solved["failed_approaches"])
        for invalid in ["", "  ", "p\nq", "a" * 301, 2]:
            with self.assertRaises(ValueError):
                coach.notes(approach=invalid)

    def test_statement_signal_and_unresolved_names(self):
        r = coach.observe("M", "t", "a", "⊢ 1 = 2", [
            dict(tactic="decide", status="error",
                 detail="Tactic `decide` proved that the proposition\n  1 = 2\nis false")])
        self.assertEqual(r["route"], "review")
        self.assertEqual(r["category"], "statement")
        miss = coach.observe("M", "u", "a", "⊢ P", [
            dict(tactic="apply Limit.exists", status="error", detail="Unknown identifier `Limit.exists`")])
        self.assertEqual(miss["unresolved_names"], ["Limit.exists"])
        self.assertEqual(miss["category"], "library")
        self.assertEqual(coach.classify("application type mismatch"), "type")

    def test_pivot_skips_tactic_fishing_for_a_missing_premise(self):
        req = dict(modules=["M"], track="m", tactics=["exact h"], pivot=True,
                   approach="split cases", need="continuity at x")
        for _ in range(2):
            result = dict(goal="⊢ P", trials=[dict(status="open", detail="unsolved")])
            observed = coach.guide(req, result, "v", lambda _: self.fail("unexpected pivot"))
            self.assertEqual(observed["progress"]["suspected_premises"], ["continuity at x"])

    def test_concurrent_writers(self):
        with concurrent.futures.ThreadPoolExecutor(max_workers=5) as pool:
            results = list(pool.map(lambda i:self.obs(str(i)),range(12)))
        self.assertEqual(len(coach.history("M","M.t",20)),12)
        self.assertEqual(sum(r["repeated"] for r in results),0)


if __name__=="__main__":
    unittest.main()
