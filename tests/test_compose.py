"""Re-create exact Lean sources and keep edits isolated from the old checkout."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import compose


class Compose(unittest.TestCase):
    def test_exact_repeated_scopes_and_unicode(self):
        header = "module\n\n" + "open scoped Topology\n" * 6 + "namespace Χ\n"
        data = {f"Demo.T{i}": f"import Demo.T{i+1}\n{header}\n-- {i}\nend Χ" for i in range(30)}
        plan = compose.factor(data)
        self.assertTrue(plan["blocks"])
        self.assertLess(len(compose.compact(plan)), sum(map(len, data.values())))
        self.assertEqual(compose.expand(plan, {}), data)

    def test_change_only_new_checkout(self):
        with TemporaryDirectory() as tmp:
            old, plan, out = [Path(tmp) / s for s in ("old", "spec.json", "new")]
            old.mkdir()
            (old / "lakefile.toml").write_text('name = "Demo"\n[[lean_lib]]\nname = "Demo"\n')
            (old / "lake-manifest.json").write_text("{}")
            (old / "lean-toolchain").write_text("leanprover/lean4:v4.36.0")
            source = "module\nnamespace T\npublic theorem trivialOne : True := trivial\nend T\n"
            (old / "Demo.lean").write_text(source)
            obj = dict(blocks={"tail": "end T\n"}, modules={"Demo.Other": [
                dict(**{"from": "Demo"}, lines=[1, 2], replace={"namespace T": "import Demo\nnamespace T"}),
                "public theorem again : True := trivialOne\n", {"use": "tail"}]})
            plan.write_text(json.dumps(obj))
            self.assertEqual(compose.run(old, out, plan=plan)["replaced"], [])
            self.assertFalse((old / "Demo/Other.lean").exists())
            self.assertEqual((out / "Demo.lean").read_text(), source)
            self.assertIn("import Demo\nnamespace T\n", (out / "Demo/Other.lean").read_text())
            with self.assertRaises(ValueError):
                compose.run(old, out, plan=plan)
            with self.assertRaises(ValueError):
                compose.run(old, old / "sub", plan=plan)
            result = compose.run(out, Path(tmp) / "packed.json", select=["Demo"])
            self.assertEqual(result["modules"], 2)
            with self.assertRaises(ValueError):
                compose.run(old, old / "Demo/Blob.lean", select=["Demo"])

    def test_bad_names_and_edits(self):
        for key, entry in (("../any", "abc"), ("Demo", {"use": "missing"}), ("Demo", {"from": "missing"}),
                           ("Demo", {"use": "x", "replace": {"wrong": "y"}})):
            with self.assertRaises(ValueError):
                compose.expand(dict(blocks={"x": "abc"}, modules={key: [entry]}), {})

    def test_explicit_groups_preserve_bodies_and_rewrite_imports_only_in_the_draft(self):
        with TemporaryDirectory() as tmp:
            old, plan, out = [Path(tmp) / s for s in ("old", "layout.json", "new")]
            (old / "Demo").mkdir(parents=True)
            (old / "lakefile.toml").write_text('name = "Demo"\n[[lean_lib]]\nname = "Demo"\n')
            (old / "lake-manifest.json").write_text("{}")
            (old / "lean-toolchain").write_text("leanprover/lean4:v4.36.0")
            base = "/- Copyright\nimport Fake\n-/\nimport Init\nnoncomputable section\ndef x := 1\n"
            proof = "theorem ok : x = 1 := rfl"
            (old / "Demo/A.lean").write_text(base, encoding="utf-8")
            (old / "Demo/B.lean").write_text("import Demo.A\nimport Init\n"+proof)
            (old / "Demo/C.lean").write_text("import Demo.B\nexample : x = 1 := ok\n")
            (old / "Demo.lean").write_text("import Demo.C\nimport Demo.B\n")
            groups = {"Demo.Core": ["Demo.A", "Demo.B"], "Demo.C": ["Demo.C"], "Demo": ["Demo"]}
            plan.write_text(json.dumps({"groups": groups}))
            result = compose.run(old, out, plan=plan)
            self.assertEqual(result["scope"], "draft_sources")
            self.assertEqual(result["relocated"], {"Demo.A": "Demo.Core", "Demo.B": "Demo.Core"})
            self.assertFalse((out / "Demo/A.lean").exists())
            self.assertEqual((old / "Demo/A.lean").read_text(), base)
            core = (out / "Demo/Core.lean").read_text()
            self.assertIn("/- Copyright\nimport Fake\n-/", core)
            self.assertEqual(core.count("import Init"), 1)
            self.assertIn("def x := 1\n\nend\nend\n", core)
            self.assertIn(proof, core)
            self.assertEqual((out / "Demo/C.lean").read_text(),
                             "import Demo.Core\nexample : x = 1 := ok\n")
            self.assertEqual((out / "Demo.lean").read_text(), "import Demo.C\nimport Demo.Core\n")
            cycle = {"Demo.Core": ["Demo.A", "Demo.C"], "Demo.B": ["Demo.B"], "Demo": ["Demo"]}
            plan.write_text(json.dumps({"groups": cycle}))
            with self.assertRaisesRegex(ValueError, "cycle"):
                compose.run(old, Path(tmp) / "cycle", plan=plan)
            self.assertFalse((Path(tmp) / "cycle").exists())

    def test_groups_reject_missing_duplicate_or_ambiguous_sources(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = {"D.A": root / "A.lean", "D.B": root / "B.lean"}
            sources["D.B"].write_text("import D.A\nexample : True := trivial")
            sources["D.A"].write_text("import Init\ndef a := 1")
            for bad in ([], {}, {"D": []}, {"D": ["D.A"]}, {"D": ["D.B", "D.A"]},
                        {"D": ["D.A", "D.A"]}, {"X": ["D.A", "D.B"]}, {"D": ["D.C"]}):
                with self.assertRaises(ValueError):
                    compose.regroup(bad, sources)
            for header in ("import Init -- license", "module", "import D.New"):
                sources["D.A"].write_text(header+"\ndef a := 1")
                with self.assertRaises(ValueError):
                    compose.regroup({"D.New": ["D.A", "D.B"]}, sources)


if __name__ == "__main__":
    unittest.main()
