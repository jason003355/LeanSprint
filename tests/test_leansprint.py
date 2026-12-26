"""Run from the repository root with python -m unittest discover -s tests -v."""
from __future__ import annotations

import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "scripts"
sys.path.insert(0, str(SCRIPTS))
from lean_batch import Batch, Worker, header, name, report
from audit import load_claims


class Project(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="leansprint test ")
        self.addCleanup(tmp.cleanup)
        self.home = Path(tmp.name)
        self.lib = self.home / ".lake/build/lib/lean"
        shutil.copytree(ROOT / "examples", self.home, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
        self.map = self.home / "claims.json"
        self.main = self.home / "Triangle/Main.lean"

    def invoke(self, *args, ok=True):
        result = sp.run([sys.executable, "-B", str(SCRIPTS / args[0]), *args[1:]],
                        cwd=self.home, text=True, encoding="utf-8",
                        stdout=sp.PIPE, stderr=sp.STDOUT, timeout=180)
        self.assertEqual(result.returncode == 0, ok, result.stdout)
        return result.stdout

    def test_plan_and_cycle(self):
        rows = load_claims(self.map)
        self.assertEqual([r["id"] for r in rows], ["Lemma 1", "Theorem 2"])
        rows[0]["depends"] = ["Theorem 2"]
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=rows)), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "cycle"):
            load_claims(self.map)

    def test_missing_claim(self):
        rows = load_claims(self.map)
        rows[1]["depends"] = ["Unknown"]
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=rows)), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Unknown prerequisite"):
            load_claims(self.map)

    def test_header(self):
        self.assertEqual(header("/- comment /- deep -/ -/\nmodule\npublic import A.B -- header\n", "T"),
                         (True, [("A.B", True)], 3))
        for source in ["import A B", "prelude", "meta import C", "public import C"]:
            with self.assertRaises(ValueError):
                header(source, "T")
        for invalid in ["../Other", "-h", "", "A..B"]:
            with self.assertRaises(ValueError):
                name(invalid)

    def test_diamond_and_invalidation(self):
        self.lib.mkdir(parents=True)
        for n, body in {"A": "", "B": "import A", "C": "import A",
                        "D": "import B\nimport C"}.items():
            source = self.home / f"{n}.lean"
            source.write_text(body, encoding="utf-8")
            target = self.lib / f"{n}.olean"
            target.touch()
            os.utime(source, (1700000000, 1700000000))
            os.utime(target, (1700000010, 1700000010))
        batch = Batch(self.home, self.lib, ["D"])
        self.assertEqual(batch.order, ["D"])
        (self.home / "A.lean").write_text("-- edited", encoding="utf-8")
        self.assertFalse(batch.unchanged())
        batch = Batch(self.home, self.lib, ["D"])
        self.assertEqual(batch.order, ["A", "B", "C", "D"])
        (self.home / "A.lean").write_text("import D", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "cycle"):
            Batch(self.home, self.lib, ["D"])

    def test_missing_report(self):
        with self.assertRaisesRegex(ValueError, "No exact axiom report"):
            report("", False, ["X"], {})

    def test_audit_and_wrong_type(self):
        output = self.invoke("audit.py", "claims.json")
        self.assertIn("PASS: 2 recorded claims", output)
        rows = load_claims(self.map)
        rows[1]["type"] = "∀ n : Nat, Triangle.total n = n"
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=rows)), encoding="utf-8")
        self.assertIn("Theorem 2:", self.invoke("audit.py", "claims.json", ok=False))

    def test_lake_map_requires_public_visibility(self):
        (self.home / "Triangle/Basic.lean").write_text(
            "module\npublic theorem hiddenUpstream : True := trivial\n", encoding="utf-8")
        self.main.write_text("module\nimport Triangle.Basic\npublic theorem exposed : True := hiddenUpstream\n",
                             encoding="utf-8")
        item = dict(id="claim", module="Triangle.Main", declaration="hiddenUpstream", type="True", depends=[])
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=[item])), encoding="utf-8")
        self.assertIn("hiddenUpstream", self.invoke("audit.py", "claims.json", ok=False))
        item["declaration"] = "exposed"
        self.map.write_text(json.dumps(dict(paper="paper.md", claims=[item])), encoding="utf-8")
        self.assertIn("PASS: 1 recorded claim", self.invoke("audit.py", "claims.json"))

    def test_axiom_rejection(self):
        self.main.write_text("axiom extra : False\ntheorem bogus : False := extra\n", encoding="utf-8")
        out = self.invoke("lean_batch.py", "verify", "Triangle.Main", "--axiom", "bogus", ok=False)
        self.assertIn("bogus depends on extra", out)

    def test_sorry(self):
        self.main.write_text("theorem unfinished : True := by sorry\n", encoding="utf-8")
        out = self.invoke("lean_batch.py", "check", "Triangle.Main", ok=False)
        self.assertIn("sorry", out)

    def test_module_boundary(self):
        self.main.write_text("example : Triangle.total 0 = 0 := rfl\n", encoding="utf-8")
        self.invoke("lean_batch.py", "check", "Triangle.Basic", "Triangle.Main")
        out = self.invoke("lean_batch.py", "verify", "Triangle.Basic", "Triangle.Main", ok=False)
        self.assertIn("Triangle.total", out)

    def test_modern_module(self):
        self.main.write_text("module\npublic import Init\npublic theorem good : True := trivial\n",
                             encoding="utf-8")
        self.invoke("lean_batch.py", "check", "Triangle.Main", "--axiom", "good")

    def test_integrated_service(self):
        def service(*args):
            return json.loads(self.invoke("lean_batch.py", *args))
        info = service("start", "--portable", "--idle", "180")
        try:
            self.assertEqual(info["runtime"], "portable")
            self.assertEqual(info["pid"], service("start", "--portable")["pid"])
            local = service("focus", "Triangle.Main", "--through", "7")
            self.assertEqual((local["mode"], local["scope"]), ("focus", "prefix"))
            check = ("check", "Triangle.Main", "--axiom", "Triangle.closedForm", "--json")
            self.assertEqual(service(*check)["mode"], "incremental")
            self.assertEqual(service(*check)["mode"], "hit")
            trial = service("probe", "Triangle.Main", "--axiom", "Triangle.closedForm",
                            "--line", "7", "--tactic", "skip", "--tactic", "exact True.intro",
                            "--tactic", "sorry", "--tactic", "omega")
            self.assertEqual(trial["base_mode"], "hit")
            self.assertEqual([x["status"] for x in trial["trials"]],
                             ["open", "error", "error", "solved"])
            repair = service("repair", "Triangle.Main", "--line", "7", "--through", "7",
                             "--tactic", "skip", "--tactic", "omega", "--axiom", "Triangle.closedForm")
            self.assertTrue(repair["ok"], repair)
            self.assertEqual(repair["scope"], "full_preflight")
            self.assertEqual(repair["replacement"], "  omega")
            original = self.main.read_text(encoding="utf-8")
            p = sp.run([sys.executable, "-B", SCRIPTS / "lean_batch.py", *check, "--stdin"],
                       input=original.replace("  omega", "  exact True.intro"),
                       cwd=self.home, capture_output=True, encoding="utf-8", timeout=90)
            self.assertEqual(p.returncode, 1, p.stderr)
            self.assertIn("Type mismatch", json.loads(p.stdout)["output"])
            self.assertEqual(service(*check)["mode"], "hit")
            self.assertEqual(self.main.read_text(encoding="utf-8"), original)
            self.assertIn("PASS: 2 recorded claims", self.invoke("audit.py", "claims.json"))
            self.assertEqual(service("stats")["counters"]["builds"], 1)
            self.assertEqual(service(*check)["mode"], "first")
            self.assertIn("Disk images require", self.invoke(
                "lean_batch.py", "prepare", "Triangle.Main", ok=False))
            self.main.write_text("example : Triangle.total 0 = 0 := rfl\n", encoding="utf-8")
            self.invoke("lean_batch.py", "check", "Triangle.Basic", "Triangle.Main")
            self.assertIn("Triangle.total", self.invoke(
                "lean_batch.py", "verify", "Triangle.Basic", "Triangle.Main", ok=False))
        finally:
            self.assertTrue(service("stop")["stopped"])

    def test_worker_repair(self):
        cwd = Path.cwd()
        os.chdir(self.home)
        self.addCleanup(os.chdir, cwd)
        worker = Worker(["lean"])
        self.addCleanup(worker.close)
        original = self.main.read_text(encoding="utf-8")

        def run():
            batch = Batch(Path("."), self.lib, ["Triangle.Main"])
            body, mapping = batch.render(["Triangle.closedForm"])
            output, failed = worker.check(batch, body)
            return report(output, failed, ["Triangle.closedForm"], mapping)

        self.assertEqual(run(), 0)
        pid = worker.proc.pid
        self.assertEqual(run(), 0)
        self.main.write_text(original.replace("  omega", "  exact False.elim"), encoding="utf-8")
        self.assertEqual(run(), 1)
        self.main.write_text(original, encoding="utf-8")
        self.assertEqual(run(), 0)
        self.assertEqual(pid, worker.proc.pid)
        self.main.write_text("import Std\n" + original, encoding="utf-8")
        self.assertEqual(run(), 0)
        self.assertNotEqual(pid, worker.proc.pid)


if __name__ == "__main__":
    unittest.main()
