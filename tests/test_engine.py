import json
import os
import platform
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import threading
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from broker import Pool, common
from engine import call, addresses
import native
import images
import from_cache
import tactics
from unittest.mock import patch
from batch import Batch

CLI = ROOT / "scripts" / "lean_batch.py"
GOOD = "import Demo.Library\nexample : useMe 1 = 2 := rfl\n"
BAD = GOOD.replace("= 2", "= 4")
BASE = "def useMe (a : Nat) := a + 1\n"


@unittest.skipUnless(os.name == "nt" and platform.machine().lower() in ("amd64", "x86_64"),
                     "Windows x64 native worker")
class Project(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        if not (native.location() / "build.json").exists():
            sp.run([sys.executable, "-B", str(ROOT / "scripts/native.py")],
                   cwd=ROOT / "examples", check=True, timeout=600)

    def setUp(self):
        self.cwd = Path.cwd()
        tmp = tempfile.TemporaryDirectory(prefix="flow test ")
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, self.cwd)
        os.chdir(tmp.name)
        self.addCleanup(setattr, images, "BASE", images.BASE)
        images.BASE = Path(tmp.name) / "cache"
        Path("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        Path("lakefile.toml").write_text('name = "demo"\n[[lean_lib]]\nname = "Demo"\n')
        Path("Demo").mkdir()
        self.lib = Path("Demo/Library.lean")
        self.lib.write_text(BASE)
        Path("Demo/Main.lean").write_text(GOOD)
        Path("Demo/Other.lean").write_text("import Demo.Library\ntheorem right : useMe 4 = 5 := rfl\n")

    def pool(self):
        p = Pool(direct=True, window_ms=45, slots=4)
        self.addCleanup(p.close)
        return p

    def test_prefix(self):
        self.assertEqual(common("αβγ", "αβδ"), 2)
        self.assertEqual(common("a", ""), 0)
        self.assertEqual(common("β", "β"), 1)

    def test_native_tactic_dependencies(self):
        lib = Path.cwd() / "build/lib/lean"
        art = lib / "Mathlib/Tactic/Ring.olean"
        art.parent.mkdir(parents=True)
        art.write_bytes(b"olean")
        generated = Path("build/ir/Mathlib/Tactic/Ring.c")
        generated.parent.mkdir(parents=True)
        generated.write_text("// Lean compiler output\n// Module: Mathlib.Tactic.Ring\n"
                             "// Imports: public import Init\n")
        with patch.object(tactics, "ROOTS", ("Ring",)):
            graph = tactics.graph([lib])
            self.assertEqual(list(graph), ["Mathlib.Tactic.Ring"])
            before = tactics.fingerprint(graph)
            art.with_suffix(".ir").write_bytes(b"new")
            self.assertNotEqual(before, tactics.fingerprint(graph))
            with self.assertRaises(ValueError):
                tactics.manifest(Path.cwd(), [lib], graph, before)
            with self.assertRaises(ValueError):
                tactics.graph([lib, lib])
            generated.write_text("// Wrong module\n")
            with self.assertRaises(ValueError):
                tactics.graph([lib])

    def test_isolated_goal_trials(self):
        p = self.pool()
        line = "example (α : Type) [Inhabited α] : Nonempty α := by exact ⟨default⟩"
        src = "import Demo.Library\n" + line + "\n"
        args = dict(modules=["Demo.Main"], text=src)
        q = dict(op="probe", line=2, column=line.index("exact")+1,
                 tactics=["infer_instance", "skip", "exact True.intro", "sorry",
                          "invalid_tactic", "exact ⟨default⟩"])
        r = p.request(**q, **args)
        self.assertTrue(r["ok"] and r["base_ok"], r)
        self.assertEqual(r["scope"], "first_goal_only")
        self.assertEqual([x["status"] for x in r["trials"]],
                         ["solved", "open", "error", "error", "error", "solved"])
        self.assertEqual(p.request(op="check", **args)["mode"], "hit")
        # Same target, different local instances. Neither edits nor trials may leak.
        bad = src.replace("[Inhabited α]", " " * len("[Inhabited α]"))
        alt = p.request(**q, modules=["Demo.Main"], text=bad)
        self.assertTrue(alt["ok"] and not alt["base_ok"], alt)
        self.assertEqual(alt["trials"][0]["status"], "error")
        self.assertFalse(p.request(op="check", modules=["Demo.Main"], text=bad)["ok"])
        self.assertEqual(p.request(**q, **args)["trials"][0]["status"], "solved")
        self.assertTrue(p.request(op="check", **args)["ok"])

    def test_probe_locations_and_batched_requests(self):
        p = self.pool()
        text = "import Demo.Library\nexample : useMe 1 = 2 := by\n  rfl\n"
        q = dict(op="probe", modules=["Demo.Main"], text=text, line=3, tactics=["rfl"])
        for invalid in [dict(line=1), dict(column=0), dict(column=4), dict(column=40),
                        dict(line=True), dict(tactics=[]), dict(tactics=["rfl"]*17),
                        dict(tactics="rfl"), dict(modules=["Demo.Main","Demo.Other"])]:
            self.assertFalse(p.request(**{**q, **invalid})["ok"])
        a = p.submit(q)
        b = p.submit({**q, "tactics": ["exact True.intro"]})
        c = p.submit(dict(op="check", modules=["Demo.Main"], text=text))
        self.assertEqual(a.result()["trials"][0]["status"], "solved")
        self.assertEqual(b.result()["trials"][0]["status"], "error")
        self.assertTrue(c.result()["ok"])

    def test_trial_reuse_is_local_to_one_snapshot_and_position(self):
        p = Pool(direct=True, slots=1)
        self.addCleanup(p.close)
        text = ("import Demo.Library\nexample : True := by\n  trivial\n"
                "example : False → False := by\n  exact id\n")
        def probe(line, codes):
            return p.request(op="probe", modules=["Demo.Main"], text=text,
                             line=line, tactics=codes)
        a = probe(3, ["exact True.intro", "skip", "skip"])
        self.assertEqual(a["trial_runs"], 2, a)
        b = probe(3, ["skip", "exact True.intro", "exact False.elim"])
        self.assertEqual(b["trial_runs"], 1, b)
        self.assertEqual([t["status"] for t in b["trials"]], ["open", "solved", "error"])
        self.assertEqual(probe(3, ["skip"])["trial_runs"], 0)
        other = probe(5, ["exact True.intro", "skip"])
        self.assertEqual(other["trial_runs"], 2)
        self.assertEqual(other["trials"][0]["status"], "error")
        self.assertTrue(p.request(op="check", modules=["Demo.Main"])["ok"])
        self.assertEqual(probe(5, ["skip"])["trial_runs"], 1)

    def test_repair_selects_after_checking_remaining_goals_and_suffix(self):
        p = Pool(direct=True, parallel=2)
        self.addCleanup(p.close)
        src = ("import Demo.Library\n"
               "theorem pair : True ∧ True := by\n"
               "  constructor\n  skip\n  trivial\n\n"
               "theorem later : True := pair.left\n")
        query = dict(op="repair", modules=["Demo.Main"], text=src, line=4, through=5,
                     tactics=["skip", "skip", "sorry", "trivial", "exact True.intro"],
                     axioms=["later"])
        result = p.request(**query)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["scope"], "full_preflight")
        self.assertEqual(result["selected"], "trivial")
        self.assertEqual(result["replacement"], "  trivial")
        self.assertEqual([r["ok"] for r in result["attempts"]], [False, False, True, True])
        self.assertIn("later", result["output"])
        self.assertEqual(p.request(op="check", modules=["Demo.Main"], axioms=["later"],
                                   text=src.replace("skip", "trivial"))["mode"], "hit")
        broken = p.request(**{**query, "text": src.replace("pair.left", "False.elim")})
        self.assertFalse(broken["ok"])
        self.assertEqual(broken["scope"], "full_preflight")
        self.assertIn("Main.lean:7", broken["output"])
        failed = p.request(**{**query, "tactics": ["skip", "invalid_tactic"]})
        self.assertFalse(failed["ok"])
        self.assertEqual(failed["scope"], "prefix")
        self.assertIsNone(failed["selected"])
        for invalid in [dict(through=3), dict(line=1), dict(through=None), dict(through=9),
                        dict(column=0), dict(tactics=["trivial\n  trivial"]), dict(tactics=[])]:
            self.assertEqual(p.request(**{**query, **invalid})["mode"], "input-error")
        self.assertEqual(Path("Demo/Main.lean").read_text(), GOOD)

    def test_repair_preserves_inline_statement_and_axiom_policy(self):
        p = Pool(direct=True)
        self.addCleanup(p.close)
        line = "theorem α : True := by skip"
        src = "import Demo.Library\naxiom untrusted : True\n" + line + "\n"
        q = dict(op="repair", modules=["Demo.Main"], text=src, line=3, through=3,
                 column=line.index("skip") + 1, tactics=["exact untrusted"], axioms=["α"])
        result = p.request(**q)
        self.assertFalse(result["ok"])
        self.assertIn("depends on untrusted", result["output"])
        valid = p.request(**{**q, "tactics": ["trivial"]})
        self.assertTrue(valid["ok"], valid)
        self.assertEqual(valid["replacement"], line.replace("skip", "trivial"))

    def test_prefix_is_never_a_full_verdict(self):
        p = Pool(direct=True)
        self.addCleanup(p.close)
        src = ("import Demo.Library\n"
               "theorem early : useMe 1 = 2 := by\n  rfl\n\n"
               "theorem later : useMe 1 = 2 := early\n")
        q = dict(op="focus", modules=["Demo.Main"], text=src, through=3)
        def check(text):
            return p.request(op="check", modules=["Demo.Main"], text=text)
        self.assertTrue(check(src)["ok"])
        edit = src.replace("early : useMe 1 = 2", "early : useMe 2 = 3")
        local = p.request(**{**q, "text": edit})
        self.assertTrue(local["ok"], local)
        self.assertEqual((local["mode"], local["scope"], local["through"]), ("focus", "prefix", 3))
        full = check(edit)
        self.assertFalse(full["ok"], full)
        self.assertIn("Main.lean:5", full["output"])
        self.assertTrue(p.request(**q, axioms=["early"])["ok"])
        self.assertFalse(p.request(**q, axioms=["later"])["ok"])
        for invalid in [dict(through=n) for n in (None, True, 0, 1, 2, 4, 99)] + [
                dict(op="check"), dict(modules=["Demo.Main","Demo.Other"]),
                dict(text=src.replace("rfl", "sorry")), dict(text=src.replace("rfl", "exact True.intro"))]:
            self.assertFalse(p.request(**{**q, **invalid})["ok"], invalid)
        self.assertTrue(check(src)["ok"])

    def test_registry(self):
        root = native.prefix("lean")
        exe = native.installed(root)
        self.assertNotEqual(exe, root / "bin/lean.exe")
        archive = root / "lib/lean/libleancpp.a"
        obj = sp.check_output([root / "bin/llvm-ar.exe", "p", archive, "ir_interpreter.cpp.obj"])
        linked = native.bind_interpreter(obj)
        start = int.from_bytes(obj[8:12], "little")
        self.assertEqual(obj[:start], linked[:start])
        self.assertEqual(obj, sp.check_output(
            [root / "bin/llvm-ar.exe", "p", archive, "ir_interpreter.cpp.obj"]))
        with self.assertRaises(ValueError):
            native.bind_interpreter(obj[:-1])
        names = native.exports(root / "lib/lean")
        self.assertIn(b"l_IO_getRandomBytes___boxed", names)
        self.assertIn(b"l_Lean_Linter_linterSetsExt", names)

    def test_import_and_diagnostics(self):
        p = self.pool()
        def check(source):
            return p.request(op="check", modules=["Demo.Main"], text=source)
        missing = check("import DoesNotExistHere\nexample : True := trivial\n")
        self.assertFalse(missing["ok"])
        self.assertIn("DoesNotExistHere", missing["output"])
        src = "module\npublic import Lean\nexample : 2 + 3 = 5 := by decide\n"
        self.assertTrue(check(src)["ok"])
        self.assertFalse(check(src.replace("= 5", "= 6"))["ok"])
        self.assertFalse(check(src.replace("by decide", "by sorry"))["ok"])
        self.assertTrue(check(src.replace("by decide", "by rfl"))["ok"])
        self.assertGreater(p.stats()["modules"], 10)
        self.assertGreater(p.stats()["import_ms"], 0)

    def test_image_roundtrip_and_invalidation(self):
        p = self.pool()
        b = Batch(Path("."), Path(".lake/build/lib/lean"), ["Demo.Main"])
        image = images.Image(p.binary, b)
        self.assertFalse(image.exists())
        result = p.request(op="prepare", modules=["Demo.Main"])
        self.assertTrue(result["ok"], result)
        self.assertTrue(image.exists())
        self.assertGreater(result["bytes"], 0)
        part = image.directory / "modules-0"
        with part.open("ab") as f:
            f.write(b"x")
        self.assertFalse(image.exists())
        # A fresh publication is required, even for an altered non-index part.
        self.assertTrue(p.request(op="prepare", modules=["Demo.Main"])["ok"])
        self.assertTrue(image.exists())
        p.clear()
        r = p.request(op="check", modules=["Demo.Main"])
        self.assertTrue(r["ok"] and r["restored"], r)
        self.assertFalse(p.request(op="check", modules=["Demo.Main"], text=BAD)["ok"])
        p.clear()
        (image.directory / "index").write_bytes(b"damaged")
        self.assertFalse(image.exists())
        r = p.request(op="check", modules=["Demo.Main"])
        self.assertTrue(r["ok"] and not r["restored"], r)

    def test_reopen_proof_checkpoint_and_reject_changed_statement(self):
        src = ("import Demo.Library\ntheorem first : useMe 1 = 2 := rfl\n"
               "theorem finalResult : useMe 1 = 2 := first\n")
        Path("Demo/Main.lean").write_text(src)
        p = self.pool()
        args = dict(modules=["Demo.Main"])
        self.assertTrue(p.request(op="check", **args)["ok"])
        capture = p.request(op="prepare", proofs=True, **args)
        self.assertTrue(capture["ok"] and capture["live"], capture)
        p.clear()
        request = dict(**args, op="solve", text=src.replace("rfl", "by sorry"),
                       local=True, only=True, tactics=["rfl"], axioms=["finalResult"])
        r = p.request(**request)
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["scope"], "kernel_dependencies")
        self.assertGreater(p.stats()["checkpoints"], 0)
        self.assertFalse(p.request(**{**request, "tactics": ["exact False.elim"]})["ok"])
        # Changing the theorem or an inlined dependency must not re-use a verdict.
        changed = request["text"].replace("1 = 2", "1 = 4", 1)
        self.assertFalse(p.request(**{**request, "text": changed})["ok"])
        self.lib.write_text(BASE.replace("+ 1", "+ 2"))
        self.assertFalse(p.request(**request)["ok"])
        self.assertFalse(p.request(op="check", **args)["ok"])

    def test_rebuilt_dependency_rejects_saved_environment(self):
        sp.run(["lake", "build", "+Demo.Library"], check=True, capture_output=True)
        p = Pool(window_ms=10)
        self.addCleanup(p.close)
        first = p.request(op="prepare", modules=["Demo.Main"])
        self.assertTrue(first["ok"], first)
        p.clear()
        restored = p.request(op="check", modules=["Demo.Main"])
        self.assertTrue(restored["ok"] and restored["restored"], restored)
        self.lib.write_text(BASE.replace("+ 1", "+ 2"))
        result = p.request(op="build", modules=["Demo.Library"])
        self.assertTrue(result["ok"], result)
        stale = p.request(op="check", modules=["Demo.Main"])
        self.assertFalse(stale["restored"], stale)
        self.assertFalse(stale["ok"], stale)
        self.assertEqual(p.stats()["invalidated"], 1)

    def test_private_library_invalidates_on_edits(self):
        root = native.prefix("lean")
        project = Path.cwd()
        dirs = [root / "lib/lean", project / ".lake/build/lib/lean"]
        dest = project / "private-output"
        with patch.object(from_cache, "library", return_value=dest):
            from_cache.compile_imports(project, root / "bin/lean.exe", dirs, "Demo.Main")
        self.assertTrue(from_cache.active(project, dest))
        self.assertTrue((dest / "Demo/Library.olean").is_file())
        self.assertFalse((dest / "Demo/Main.olean").exists())
        self.lib.write_text(BASE.replace("+ 1", "+ 2"))
        self.assertFalse(from_cache.active(project, dest))
        self.lib.write_text(BASE)
        self.assertTrue(from_cache.active(project, dest))
        (dest / "Demo/Library.olean").write_bytes(b"stale")
        self.assertFalse(from_cache.active(project, dest))

    def test_invalid_inputs(self):
        p = self.pool()
        for mods in [[], ["-abc"], ["Demo.Bad"], ["../Main"], ["Demo.Main", "Demo.Other"]]:
            r = p.request(op="check", modules=mods, text=BAD)
            self.assertFalse(r["ok"])
        self.lib.write_text("import Demo.Main\n")
        self.assertIn("cycle", p.request(op="check", modules=["Demo.Main"])["output"])

    def test_branch_isolation_and_recovery(self):
        p = self.pool()
        send = lambda s: p.submit(dict(op="check", modules=["Demo.Main"], text=s))
        jobs = [send(s) for s in (GOOD, GOOD, BAD, GOOD.replace("rfl", "by rfl"))]
        values = [x.result() for x in jobs]
        self.assertEqual([x["ok"] for x in values], [True, True, False, True], values)
        self.assertIn("Main.lean:2", values[2]["output"])
        self.assertEqual(p.stats()["joined"], 1)
        self.assertEqual(p.stats()["starts"], 1)
        self.assertEqual(send(BAD).result()["mode"], "hit")
        self.assertEqual(send(GOOD).result()["mode"], "hit")
        self.assertEqual(Path("Demo/Main.lean").read_text(), GOOD)
        self.lib.write_text(BASE.replace("+ 1", "+ 10"))
        self.assertFalse(send(GOOD).result()["ok"])
        self.lib.write_text(BASE)
        self.assertTrue(send(GOOD).result()["ok"])
        self.assertFalse(send("theorem fake : True := by sorry\n").result()["ok"])

    def test_default_worker_drains_waiting_variants(self):
        p = Pool(direct=True)
        self.addCleanup(p.close)
        self.assertEqual(p.window, 0)
        base = dict(op="check", modules=["Demo.Main"])
        self.assertTrue(p.request(**base)["ok"])
        w, = p.pool.values()
        release = threading.Event()
        w.executor.submit(release.wait, 10)
        try:
            requests = [p.submit(dict(base, text=s)) for s in (BAD, GOOD, BAD)]
            deadline = time.monotonic() + 5
            while time.monotonic() < deadline:
                with w.pending_lock:
                    if len(w.pending) == 3:
                        break
                time.sleep(0.01)
            else:
                self.fail("Worker did not queue all variants")
        finally:
            release.set()
        self.assertEqual([r.result(timeout=10)["ok"] for r in requests], [False, True, False])
        self.assertEqual(p.stats()["joined"], 1)

    def test_official_build_then_recheck(self):
        p = self.pool()
        builds = [p.submit(dict(op="build", modules=[n]))
                  for n in ["Demo.Main", "Demo.Other", "Demo.Main"]]
        for b in builds:
            r = b.result()
            self.assertTrue(r["ok"], r)
            self.assertEqual(len(r["targets"]), 2)
        self.assertEqual(p.stats()["builds"], 1)
        self.assertEqual(p.stats()["build_requests"], 3)
        self.assertTrue(p.request(op="build", modules=["Demo.Other"], axioms=["right"])["ok"])
        Path("Demo/Other.lean").write_text("axiom added : False\ntheorem fake : False := added\n")
        r = p.request(op="build", modules=["Demo.Other"], axioms=["fake"])
        self.assertFalse(r["ok"])
        self.assertIn("depends on added", r["output"])

    def test_stale_inflight(self):
        p = self.pool()
        f = p.submit(dict(op="check", modules=["Demo.Main"]))
        deadline = time.monotonic() + 10
        while not p.stats().get("starts") and time.monotonic() < deadline:
            time.sleep(0.01)
        self.lib.write_text(BASE + "-- changed during feedback\n")
        self.assertEqual(f.result()["mode"], "stale")

    def test_client_processes(self):
        def cmd(*args):
            return json.loads(sp.check_output([sys.executable, "-B", str(CLI), *args]))
        info = cmd("start", "--idle", "90")
        clients = []
        try:
            self.assertEqual(info["runtime"], "indexed")
            self.assertEqual(info["pid"], cmd("start")["pid"])
            self.assertEqual(cmd("focus", "Demo.Main", "--through", "2")["scope"], "prefix")
            repair = cmd("repair", "Demo.Main", "--line", "2", "--through", "2",
                         "--column", str(GOOD.splitlines()[1].index("rfl") + 1),
                         "--tactic", "by skip", "--tactic", "by rfl")
            self.assertEqual(repair["selected"], "by rfl")
            self.assertEqual(cmd("prime", "Demo.Main")["queued"], ["Demo.Main"])
            self.assertIn("Demo.Main", cmd("stats")["last_prime"])
            for i in range(2):
                clients.append(sp.Popen([sys.executable, "-B", str(CLI), "connect"],
                                        stdin=sp.PIPE, stdout=sp.PIPE, encoding="utf-8"))
            for case in [(GOOD, BAD), (BAD, GOOD)]:
                for c, text in zip(clients, case):
                    c.stdin.write(json.dumps(dict(op="check", modules=["Demo.Main"], text=text)) + "\n")
                    c.stdin.flush()
                for c, text in zip(clients, case):
                    r = json.loads(c.stdout.readline())
                    self.assertEqual(r["ok"], text == GOOD, r)
            self.assertEqual(call({"op": "stats"})["counters"]["starts"], 1)
        finally:
            for c in clients:
                c.stdin.close()
                c.wait(timeout=10)
                c.stdout.close()
            self.assertTrue(cmd("stop")["stopped"])
        for _ in range(100):
            if not addresses()[1].exists():
                return
            time.sleep(0.01)
        self.fail("endpoint key remained")


if __name__ == "__main__":
    unittest.main()
