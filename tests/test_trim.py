"""A smaller import list must preserve the other source and the declared interfaces."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import trim


class Narrow(unittest.TestCase):
    def test_only_one_plain_header(self):
        code = "/- import Mathlib -/\nimport Mathlib\n-- import Mathlib\n"
        self.assertEqual(trim.split(code, "A"), ("/- import Mathlib -/\n", "-- import Mathlib\n"))
        for code in ("", "import Mathlib.Init", "module\nimport Mathlib",
                     "import X\nimport Mathlib", "import Mathlib -- keep"):
            with self.assertRaises(ValueError):
                trim.split(code, "A")

    def test_original_probe_and_checked_projection(self):
        def run(job):
            self.assertEqual(job["op"], "inspect_imports")
            self.assertEqual(job["modules"], ["A"])
            text = job["text"]
            token = text.split('logInfo ("')[1].split('"')[0]
            self.assertIn("theorem p", text)
            scan = text.startswith("import Mathlib\n")
            needs = dict(names=["Mathlib.Init"], deps=[[]], used=[0], instances=[])
            detail = [9000 if scan else 30, [needs if scan else None, [["p", ["True", ""]]]]]
            return dict(ok=True, output=token+json.dumps(detail)+"\n")
        with TemporaryDirectory() as folder, patch.object(trim, "call", side_effect=run) as call:
            path = Path(folder) / "A.lean"
            src = b"\xef\xbb\xbf-- paper\r\nimport Mathlib\r\ntheorem p : True := trivial\r\n"
            path.write_bytes(src)
            stats = trim.narrow(Path(folder), ["A"], {"A"})
            self.assertEqual(call.call_count, 2)
            self.assertEqual(stats["modules"]["A"]["after"], 30)
            self.assertEqual(path.read_bytes(), src.replace(b"Mathlib", b"Mathlib.Init"))

    def test_import_order_of_competing_instances(self):
        # The normal import order is A, B, C, D. Importing only C, D loads
        # B before A. An explicit import of A restores instance priority.
        info = dict(names=["Mathlib."+x for x in "ABCD"], deps=[[], [], [1], [0]],
                    used=[3, 0, 1, 2], instances=[])
        self.assertEqual(trim.imports(info), ["Mathlib.C", "Mathlib.D"])
        info["instances"] = [[1, 0]]
        self.assertEqual(trim.imports(info), ["Mathlib.A", "Mathlib.C", "Mathlib.D"])

    def test_core_only_and_implicit_base_module(self):
        info = dict(names=["Init.Core", "Mathlib.Init", "Mathlib.Tactic.Ring"],
                    deps=[[], [0], [1]], used=[0], instances=[])
        self.assertEqual(trim.imports(info), ["Mathlib.Init"])
        info["used"].append(2)
        self.assertEqual(trim.imports(info), ["Mathlib.Tactic.Ring"])

    def test_consumer_needs_and_read_only_preview(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            a = root / "A.lean"
            b = root / "B.lean"
            original = b"import Mathlib\ndef a := 1\n"
            a.write_bytes(original)
            b.write_text("import A\ntheorem later : a = 1 := by ring\n")
            (root / "A.olean").write_bytes(b"already built")
            project = trim.Batch(root, root, ["B"], all_sources=True)
            def inspect(mod, text, *, suggest):
                self.assertIn("theorem later", text)
                self.assertIn("def a", text)
                if not suggest:
                    self.assertTrue(text.startswith("import Mathlib.Tactic.Ring\n"))
                return (8 if suggest else 4, ["Mathlib.Tactic.Ring"], ["a", "later"])
            with patch.object(trim, "inspect", side_effect=inspect):
                changes, result = trim.proposal(project)
            self.assertEqual(result["checked"], 2)
            self.assertEqual(set(changes), {a})
            self.assertEqual(a.read_bytes(), original)
            self.assertIn(b"import Mathlib.Tactic.Ring", changes[a])

    def test_selected_branch_and_changed_inputs(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for n in ("A", "B"):
                (root / (n+".lean")).write_text("import Mathlib\ndef "+n+" := 1\n")
            (root / "C.lean").write_text("import A\nimport B\ndef c := A+B\n")
            def inspect(mod, text, *, suggest):
                self.assertNotIn("def B", text)
                self.assertNotIn("def c", text)
                return (8 if suggest else 4, ["Mathlib.Init"], ["A"])
            with patch.object(trim, "inspect", side_effect=inspect):
                trim.narrow(root, ["A"], {"A", "B", "C"})
            self.assertEqual((root / "B.lean").read_text(), "import Mathlib\ndef B := 1\n")
            plan = trim.Batch(root, root, ["C"], all_sources=True)
            (root / "C.lean").write_text("import A\nimport B\ndef changed := A+B\n")
            with patch.object(trim, "inspect", side_effect=[(8, ["Mathlib.Init"], ["A"]),
                                                            (4, [], ["A"])]):
                with self.assertRaisesRegex(ValueError, "changed"):
                    trim.proposal(plan)

    def test_all_or_nothing_across_multiple_entry_points(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            for n in ("A", "B"):
                (root / (n+".lean")).write_text("import Mathlib\ndef "+n+" := 1\n")
            with patch.object(trim, "inspect", side_effect=[(8, ["Mathlib.Init"], ["A", "B"]),
                                                            (4, [], ["A", "different B"])]):
                with self.assertRaises(ValueError):
                    trim.narrow(root, [], {"A", "B"})
            for n in ("A", "B"):
                self.assertEqual((root / (n+".lean")).read_text(), "import Mathlib\ndef "+n+" := 1\n")

    def test_reject_changed_definitions_and_unchecked_imports(self):
        ok = (4, ["Mathlib.Init"], [["p", ["T", "original"]]])
        for invalid in ((5, [], ok[2]), (2, [], [["p", ["T", "other"]]]),
                        (1, [], [["p", ["U", "original"]]])):
            with TemporaryDirectory() as folder, patch.object(trim, "inspect", side_effect=[ok, invalid]):
                path = Path(folder) / "A.lean"
                path.write_bytes(b"import Mathlib\n")
                with self.assertRaises(ValueError):
                    trim.narrow(Path(folder), ["A"], {"A"})
                self.assertEqual(path.read_bytes(), b"import Mathlib\n")
        with patch.object(trim, "call", return_value={"ok": False, "output": "missing syntax"}):
            with self.assertRaisesRegex(ValueError, "missing syntax"):
                trim.inspect("A", "source", suggest=False)


if __name__ == "__main__":
    unittest.main()
