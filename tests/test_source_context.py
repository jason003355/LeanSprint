"""Read-only context extraction and time accounting for Windows agent clients."""
from contextlib import chdir
import json
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
import gateway
import source_context as sc

FIRST = """import Init
namespace A
/- /- nested -/
theorem ghost : False := by sorry
-/
theorem a (n : Nat) : n = n := by
  sorry
-- proof boundary

theorem b : True := by trivial
end A
"""
OLD = FIRST.replace("  sorry", "  rfl")
SECOND = "namespace B\ntheorem t : True := by admit\nend B\n"


class ContextTests(unittest.TestCase):
    def test_slots_with_evidence(self):
        row = sc.excerpts(FIRST, OLD)
        self.assertEqual(row["total_targets"], 1)
        self.assertEqual(row["targets"][0], dict(name="A.a", line=6, body_line=6,
                                                prior_line=6, same_header_tokens=True))
        self.assertIn("  rfl", row["prior"])
        self.assertNotIn("ghost", row["prior"])
        self.assertIn("-- proof boundary", row["source"])
        self.assertFalse(row["incomplete_targets"])
        self.assertEqual(row["omitted"], 0)

    def test_changed_headers_and_ambiguous_names(self):
        prior = OLD.replace("n : Nat", "n : Int")
        self.assertFalse(sc.excerpts(FIRST, prior)["targets"][0]["same_header_tokens"])
        self.assertFalse(sc.excerpts(FIRST, prior*2)["prior"])
        self.assertFalse(sc.excerpts(FIRST, OLD.replace("namespace A", "namespace Elsewhere"))["prior"])
        self.assertEqual(sc.excerpts(FIRST, targets=["A.b"])["targets"][0]["name"], "A.b")

    def test_bounded_response_keeps_the_target_and_reports_large_omissions(self):
        src = ("-- long unrelated context" + "w"*40 + "\n") * 1200 + FIRST
        row = sc.excerpts(src, OLD, limit=900)
        self.assertTrue(row["omitted"])
        self.assertIn("theorem a", row["source"])
        self.assertIn("[L", row["source"])
        self.assertLessEqual(len(row["source"])+len(row["prior"]), 900)
        self.assertTrue(sc.excerpts(FIRST, OLD, limit=15)["incomplete_targets"])
        self.assertTrue(sc.excerpts(FIRST, OLD, limit=15)["prior_truncated"])

    def test_multiple_files_from_relative_prior_tree(self):
        with tempfile.TemporaryDirectory(prefix="LS 文件 ") as tmp, chdir(tmp):
            Path("F").mkdir()
            Path("old/F").mkdir(parents=True)
            Path("F/A.lean").write_text(FIRST, encoding="utf-8-sig")
            Path("F/B.lean").write_text(SECOND, encoding="utf8")
            Path("old/F/A.lean").write_text(OLD, encoding="utf8")
            result = sc.context(["F.A","F.B"], donor="old")
            self.assertIn("rfl", result["modules"]["F.A"]["prior"])
            self.assertFalse(result["modules"]["F.B"]["prior"])
            self.assertEqual(result["modules"]["F.B"]["targets"][0]["name"],"B.t")
            self.assertFalse(Path(".lake").exists())
            cmd = [sys.executable, "-B", "-X", "utf8", str(SCRIPTS/"lean_batch.py"),
                   "context", "F.A", "F.B", "--from", "old"]
            self.assertEqual(json.loads(sp.check_output(cmd)), result)
            self.assertEqual(Path("F/A.lean").read_text(encoding="utf-8-sig"), FIRST)

    def test_reject_outside_inappropriate_or_stale_sources(self):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            Path("Demo.lean").write_text(FIRST, encoding="utf8")
            Path("other.json").write_text("{}", encoding="utf8")
            for opts in [dict(src=".."), dict(donor="../other.lean"), dict(donor="other.json")]:
                with self.assertRaises(ValueError):
                    sc.context(["Demo"], **opts)
            for mods in [[], [".."], ["../Demo"], ["F/A"], ["Demo", "Demo"]]:
                with self.assertRaises(ValueError):
                    sc.context(mods)
            with patch.object(sc, "stamp", side_effect=[(23, 100), (24, 100)]):
                with self.assertRaisesRegex(ValueError, "changed"):
                    sc.context(["Demo"])

    def test_read_only_tool_uses_no_service_and_preserves_session_deadline(self):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            Path("Demo.lean").write_text(FIRST, encoding="utf8")
            tools = {t["name"]:t for t in gateway.catalog()}
            self.assertTrue(tools["sprint_context"]["annotations"]["readOnlyHint"])
            msg = dict(jsonrpc="2.0", id=1, method="tools/call",
                       params=dict(name="sprint_context", arguments=dict(modules=["Demo"])))
            session = gateway.Session([], True, budget=20)
            with patch.object(gateway.engine, "acquire", side_effect=AssertionError), \
                 patch.object(gateway.time, "monotonic", side_effect=[4.,6.,22.,26.]):
                first = gateway.dispatch(msg, session, tools)
                again = gateway.dispatch(msg, session, tools)
            timings = [json.loads(r["result"]["content"][0]["text"])["timing"] for r in [first,again]]
            self.assertEqual(timings, [dict(tool_s=2, session_remaining_s=18),
                                       dict(tool_s=4, session_remaining_s=0)])
            self.assertIsNone(session.pid)

    def test_stdio_reports_clock_only_on_request(self):
        with tempfile.TemporaryDirectory() as tmp, chdir(tmp):
            Path("Demo.lean").write_text(FIRST, encoding="utf8")
            line=json.dumps(dict(jsonrpc="2.0", id=1, method="tools/call", params=dict(
                name="sprint_context", arguments=dict(modules=["Demo"])))) + "\n"
            for args in ([], ["--budget-seconds","300"]):
                response = sp.check_output([sys.executable, "-B", str(SCRIPTS/"lean_batch.py"),
                          "mcp", *args],input=line.encode(), timeout=20)
                ans = json.loads(json.loads(response)["result"]["content"][0]["text"])
                self.assertEqual("session_remaining_s" in ans["timing"],bool(args))
                self.assertGreaterEqual(ans["timing"]["tool_s"],0)
                self.assertEqual(ans["modules"]["Demo"]["total_targets"],1)


if __name__ == "__main__":
    unittest.main()
