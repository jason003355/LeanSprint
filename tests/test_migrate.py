"""Exercise the one-command revision path on a real multi-file Lean project."""
from contextlib import chdir
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import migrate
import transfer


class Revision(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(prefix="LeanSprint 修订 ")
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name).resolve()
        self.old, self.new, self.cache = [self.base / d for d in ("old", "new", "cache")]
        for d in (self.old, self.new, self.cache):
            (d / "Demo").mkdir(parents=True)
            (d / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (d / "lakefile.toml").write_text('name = "example"\n[[lean_lib]]\nname = "Demo"\n')
            (d / "lake-manifest.json").write_text('{"packages":[]}')
        self.a = "theorem helper (n : Nat) : n + 1 > n := by omega\n"
        self.b = "import Demo.A\ntheorem resultT (n : Nat) : n + 2 > n := by omega\n"
        for d in (self.new, self.old):
            (d / "Demo/A.lean").write_text(self.a)
            (d / "Demo/B.lean").write_text(self.b)
        (self.new / "paper.md").write_text("Theorem 1. Increasing.\nProof. By arithmetic.")
        self.map = self.new / "claims.json"

    def typed(self, proposition):
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=[
            dict(id="Theorem 1", module="Demo.B", declaration="resultT", type=proposition, depends=[])])))

    def test_unindented_delimiters_belong_to_the_previous_proof(self):
        text = ("lemma a : True := by {\n  exact True.intro\n}\n"
                "lemma b : True := (\n  True.intro\n)\n"
                "lemma c : True := by trivial\n")
        proofs = [(m["name"], term) for m, _, _, term in transfer.declarations(text)]
        self.assertEqual(proofs, [("a", "by {\n  exact True.intro\n}"),
                                  ("b", "(\n  True.intro\n)"), ("c", "by trivial")])

    def test_one_index_across_modules(self):
        with patch.object(transfer, "sources", wraps=transfer.sources) as read:
            with transfer.prepared(self.old):
                for n in ["A", "B"]:
                    transfer.propose(self.old, self.new / f"Demo/{n}.lean", "theorem p : True := by sorry", [])
            self.assertEqual(read.call_count, 1)
            self.assertFalse(transfer._snapshots)

    def test_ambiguous_same_module(self):
        text = self.a + self.a
        (self.old / "Demo/A.lean").write_text(text)
        diff = migrate.delta(migrate.inventory(self.old), migrate.inventory(self.new, project=True))
        self.assertEqual({r["change"] for r in diff if r["module"] == "Demo.A"}, {"ambiguous"})

    def test_output_and_donor_isolation(self):
        with chdir(self.new), self.assertRaises(ValueError):
            migrate.run(["Demo.B"], self.cache, self.old / "out", self.old)
        self.assertFalse((self.old / "out").exists())

    def test_recovery_and_strict_types(self):
        (self.new / "Demo/A.lean").write_text(self.a.replace("omega", "sorry"))
        (self.new / "Demo/B.lean").write_text(self.b.replace("omega", "exact Nat.zero"))
        initial = migrate.source_key(self.new)
        self.typed("∀ n : Nat, n + 2 > n")
        out = self.base / "results"
        with chdir(self.new):
            r = migrate.run(["Demo.B"], self.cache, out, self.old, claims=self.map)
        self.assertTrue(r["ok"], r)
        self.assertTrue(r["audit"]["claim_check"]["ok"])
        self.assertEqual(r["recovery"]["isolated"], 1)
        self.assertGreaterEqual(r["verified_imports"], 1)
        self.assertEqual(migrate.source_key(self.new), initial)
        self.assertNotIn("sorry", (out/"project/Demo/A.lean").read_text())
        self.assertIn("proposals", json.loads((out/"migration.json").read_text()))

    def test_wrong_type_stops_export(self):
        self.typed("∀ n : Nat, n + 2 = n")
        out = self.base / "mismatch"
        with chdir(self.new):
            r = migrate.run(["Demo.B"], self.cache, out, self.old, claims=self.map)
        self.assertFalse(r["ok"])
        self.assertFalse(r["audit"]["claim_check"]["ok"])
        self.assertEqual(r["verified_imports"], 0)
        self.assertFalse((out / "project").exists())
