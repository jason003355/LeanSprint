"""Differential tests against the pinned upstream Windows compiler."""
import os
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import graph
import kernel
import native
import regions
import tactics


class Archive(unittest.TestCase):
    def test_verify_tactic_archive_before_linking(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            source = root / "tactics.a"
            source.write_bytes(b"compiled library")
            stored = root / "cache/build.a"
            new = root / "restored.a"
            self.assertFalse(tactics.restore_archive(stored, new))
            tactics.keep_archive(source, stored)
            self.assertTrue(tactics.restore_archive(stored, new))
            self.assertEqual(source.read_bytes(), new.read_bytes())
            stored.write_bytes(b"different object")
            self.assertFalse(tactics.restore_archive(stored, new))
            self.assertFalse(new.exists())
            tactics.keep_archive(source, stored)
            stored.with_suffix(".sha256").write_bytes(b"\xff")
            self.assertFalse(tactics.restore_archive(stored, new))
            self.assertFalse(new.exists())


@unittest.skipUnless(os.name == "nt" and kernel.active(), "installed Windows kernel")
class Compiler(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = native.prefix("lean")
        cls.stock = cls.root / "bin/lean.exe"
        if not (native.location() / "build.json").is_file():
            native.compile_worker(cls.root, native.location())
        cls.fast = native.compiler(cls.root)

    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix="lean compiler ")
        self.addCleanup(folder.cleanup)
        self.cwd = Path(folder.name)
        self.lib = self.cwd / "lib"
        self.lib.mkdir()
        search = os.pathsep.join(map(str, [self.root / "lib/lean", self.lib]))
        self.env = dict(os.environ, LEAN_PATH=search, LEAN_SYSROOT=str(self.root))
        for key in (regions.VARIABLE, regions.TABLES):
            self.env.pop(key, None)

    def compile(self, exe, module, text, directory, success=True):
        src = self.cwd / (module + ".lean")
        src.write_text(text, encoding="utf-8")
        output = directory / (module + ".olean")
        proc = sp.run([exe, "-j2", "-DwarningAsError=true", src.name, "-o", output],
                      cwd=self.cwd, env=self.env, capture_output=True, timeout=120,
                      encoding="utf-8", errors="replace")
        self.assertEqual(proc.returncode == 0, success, (proc.stdout, proc.stderr))
        if not success:
            self.assertFalse(output.exists())
        return proc.stdout + proc.stderr

    def compare(self, module, text, success=True):
        out = self.cwd / "comparison"
        out.mkdir(exist_ok=True)
        baseline = self.compile(self.stock, module, text, self.lib, success)
        result = self.compile(self.fast, module, text, out, success)
        self.assertEqual(result, baseline)
        if success:
            actual = graph.parts(out / module)
            self.assertIn(".olean", actual)
            self.assertEqual(actual, graph.parts(self.lib / module))
        return result

    def test_exported_private_and_legacy_imports(self):
        self.compare("Defs", "module\n@[expose] public def value : Nat := 1\n"
                     "def extra : Nat := 9\npublic theorem valid : value = 1 := rfl\n")
        self.assertTrue((self.lib / "Defs.olean.private").is_file())
        pack = self.cwd / "packages.lfr"
        self.assertGreaterEqual(regions.write([self.lib], pack), 3)
        self.env[regions.VARIABLE] = str(pack)
        self.compare("Pub", "module\npublic import Defs\npublic theorem a : value = 1 := valid\n")
        self.compare("Priv", "module\nimport all Defs\ntheorem b : extra = 9 := rfl\n")
        self.compare("Legacy", "import Defs\ntheorem c : value = 1 := valid\n")
        # The dependency has changed since packing. A stale mapping would fail
        # this test by accepting value = 1 or rejecting the new equality.
        self.compile(self.stock, "Defs", "module\n@[expose] public def value : Nat := 3\n",
                     self.lib)
        self.compare("Fresh", "module\nimport Defs\ntheorem d : value = 3 := rfl\n")
        self.compare("Stale", "module\nimport Defs\ntheorem e : value = 1 := rfl\n", False)

    def test_rejects_errors_and_preserves_axiom_dependencies(self):
        self.compare("FalseClaim", "theorem impossible : False := True.intro\n", False)
        self.compare("Unfinished", "theorem gap : False := by sorry\n", False)
        output = self.compare("Axioms", "axiom x : False\ntheorem first : False := x\n"
                              "theorem second : True := False.elim first\n"
                              "#print axioms first\n#print axioms second\n"
                              "theorem independent : True := True.intro\n#print axioms independent\n")
        self.assertIn("'second' depends on axioms: [x]", output)
        self.assertIn("'independent' does not depend on any axioms", output)


if __name__ == "__main__":
    unittest.main()
