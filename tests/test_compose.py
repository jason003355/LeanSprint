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


if __name__ == "__main__":
    unittest.main()
