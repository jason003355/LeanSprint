"""Exercise private builds with real module boundaries and the official toolchain."""
from __future__ import annotations

import json
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess as sp
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import from_cache
import brief
import graph
import port
import prebuild
import recover
import work
from batch import Batch


class Planner(unittest.TestCase):
    def test_handoff_preserves_busy_open_and_requested_workers(self):
        from broker import Job, Pool
        from unittest.mock import Mock
        for idle, settled, request in [(False, True, False), (True, False, False), (True, True, True)]:
            with self.subTest(idle=idle, settled=settled, request=request):
                old, new = Mock(), Mock()
                old.tail.done.return_value = idle
                old.resolved = settled
                scheduler = Mock(workers=1, pool={"kept": old})
                job = Job(dict(op="adopt", key="incoming", worker=new))
                Pool.adopt(scheduler, job, {"kept"} if request else {})
                self.assertEqual(scheduler.pool, {"kept": old})
                old.close.assert_not_called()
                new.close.assert_called_once_with()
                self.assertTrue(job.future.result()["ok"])

    def test_delayed_source_only_runnable_after_its_own_imports(self):
        imports = {"Base": [], "Left": ["Base"], "Right": ["Base"], "Top": ["Left", "Right"]}
        done, polls = [], []
        def check(n):
            self.assertTrue(set(imports[n]).issubset(done))
            done.append(n)
            return n == "Base"
        def receive(hits, built):
            polls.append((hits, built))
            if len(polls) == 1:
                return ["Top"], False
            self.assertEqual(done, ["Base", "Right"])
            return ["Left"], True
        hits, built = graph.dispatch(imports, *graph.plan(imports, ["Top"]), 1, check,
                                     delayed=["Top", "Left"], receive=receive)
        self.assertEqual(done, ["Base", "Right", "Left", "Top"])
        self.assertEqual(hits, ["Base"])
        self.assertEqual(built, done[1:])
        self.assertEqual(polls, [(0, 0), (1, 1)])

    def test_failed_or_duplicate_submission_stops_the_build(self):
        imports = {"A": []}
        for released in ([], ["A", "A"]):
            with self.assertRaisesRegex(ValueError, "duplicate|Unfinished"):
                graph.dispatch(imports, *graph.plan(imports, ["A"]), 1, self.fail,
                               delayed=["A"], receive=lambda *args: (released, True))

    def test_competing_verified_writers_must_produce_identical_outputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            target, entry = root / "Proof", root / "units" / "same"
            output = target.with_suffix(".olean")
            output.write_bytes(b"checked")
            first = graph.store(entry, target, "same")
            self.assertEqual(graph.store(entry, target, "same"), first)
            output.write_bytes(b"different")
            with self.assertRaisesRegex(ValueError, "Conflicting"):
                graph.store(entry, target, "same")
            self.assertEqual(graph.parts(entry / "blob"), first)

    def test_pipelined_failure_never_commits_a_half_search(self):
        graph1 = {"A": [], "B": ["A"]}
        plan = graph.plan(graph1, ["B"])
        used = threading.Event()
        def check(module, ready):
            if module == "A":
                ready()
                self.assertTrue(used.wait(5))
                raise ValueError("late search failure")
            used.set()
            return True
        with self.assertRaisesRegex(ValueError, "late search failure"):
            graph.dispatch(graph1, *plan, 2, check, pipeline=True)

    def test_long_chain_and_failed_sibling(self):
        deps = {i: [i-1] if i else [] for i in range(3000)}
        deps[3000] = [100]
        plan = graph.plan(deps, [2999, 3000])
        self.assertEqual(plan[2][0], 3000)
        def check(n):
            if n == 3000:
                raise graph.DeclarationError("unbound type")
            return False
        problems = {}
        _, built = graph.dispatch(deps, *plan, 2, check, problems=problems)
        self.assertEqual(built, list(range(3000)))
        self.assertEqual(problems, {3000: "unbound type"})
        with self.assertRaisesRegex(ValueError, "unbound type"):
            graph.dispatch(deps, *plan, 1, check)

    def test_share_only_on_large_change(self):
        hashes = {f"Demo.Source{i}": "new" for i in range(100)}
        previous = dict(inputs={str(port.path(n)): "new" for n in hashes})
        self.assertTrue(graph.large_change({}, list(hashes), hashes))
        self.assertFalse(graph.large_change(previous, list(hashes), hashes))
        hashes["Demo.Source0"] = "edit"
        self.assertFalse(graph.large_change(previous, list(hashes), hashes))
        for n in list(hashes)[:64]:
            hashes[n] = "edit"
        self.assertTrue(graph.large_change(previous, list(hashes), hashes))

    def test_only_real_placeholder_warnings_are_allowed_in_a_sketch(self):
        warning = dict(severity="warning", kind="hasSorry", pos={"line": 3})
        self.assertEqual(graph.draft_messages("A", json.dumps(warning)), [3])
        for bad in (dict(warning, kind="unusedVariables"), dict(warning, severity="error")):
            with self.assertRaisesRegex(ValueError, "A"):
                graph.draft_messages("A", json.dumps(bad))
        with self.assertRaisesRegex(ValueError, "Unexpected compiler"):
            graph.draft_messages("A", "Lean output outside JSON")

    def test_open_dependencies_pass_through_finished_modules(self):
        imports = dict(A=[], B=[], C=["A"], D=["C", "B"], E=["D"])
        staged = {port.path(n): None for n in "ABDE"}
        view = port.frontier(dict(imports=imports, targets=["E"]), staged)
        self.assertEqual(view["ready"], ["A", "B"])
        self.assertEqual(view["blocked_by"], {"D": ["A", "B"], "E": ["D"]})

    def test_critical_path_and_cycle(self):
        deps = dict(A=[], B=[], C=["A"], D=["A"], E=["C", "D"], F=["B", "E"])
        plan = graph.plan(deps, ["F"])
        order, _, distance = plan
        self.assertEqual(distance["A"], 4)
        visited = []
        def check(n):
            self.assertTrue(all(d in visited for d in deps[n]))
            visited.append(n)
            return n == "C"
        hits, built = graph.dispatch(deps, *plan, 1, check)
        self.assertEqual(visited[0], "A")
        self.assertEqual(hits, ["C"])
        self.assertEqual(len(built), len(order)-1)
        with self.assertRaisesRegex(ValueError, "cycle"):
            graph.plan(dict(A=["B"], B=["A"]), ["A"])

    def test_only_private_bytes_can_be_ignored(self):
        outputs = {ext: "orig" for ext in graph.PARTS}
        def signatures(files):
            return graph.interfaces("A", files, ["interface"], ["private"])
        public, private = signatures(outputs)
        for ext in graph.PARTS:
            other, full = signatures(dict(outputs, **{ext: "changed"}))
            self.assertNotEqual(private, full)
            self.assertEqual(public == other, ext in (".olean.server", ".olean.private"))
        self.assertNotEqual(public, graph.interfaces("A", outputs, ["new"], ["private"])[0])
        legacy = signatures({".olean": "same"})
        self.assertEqual(legacy[0], legacy[1])


class Build(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(prefix="LeanSprint graph ")
        self.addCleanup(temp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(temp.name)
        self.root = Path.cwd()
        self.store = self.root / "store"
        self.dest = self.root / "library"
        self.config = Path("lakefile.toml")
        self.config.write_text('name = "example"\n[[lean_lib]]\nname = "Demo"\n')
        Path("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        Path("lake-manifest.json").write_text('{"packages":[]}')
        prefix = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip())
        self.dirs = [prefix / "lib/lean", self.root / ".lake/build/lib/lean"]
        self.lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
        Path("Demo").mkdir()
        self.base = "module\npublic theorem stable (n : Nat) : n = n := Eq.refl n\n"
        self.alt = self.base.replace("Eq.refl n", "Eq.trans (Eq.refl n) (Eq.refl n)")
        self.write("Base", self.base)
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem left (n : Nat) : n = n := stable n\n")
        self.write("Right", "module\npublic import Demo.Base\n"
                   "public theorem right (n : Nat) : n = n := stable n\n")
        self.write("Both", "module\npublic import Demo.Left\npublic import Demo.Right\n"
                   "public theorem bothSides : 1 = 1 := Eq.trans (left 1) (right 1)\n")
        self.write("Inside", "module\nimport all Demo.Base\n"
                   "theorem inside (n : Nat) : n = n := stable n\n")
        self.write("Old", "import Demo.Both\ntheorem inLegacy : 1 = 1 := bothSides\n")
        self.targets = ["Demo.Both", "Demo.Inside", "Demo.Old"]

    def write(self, module, text):
        (Path("Demo") / (module + ".lean")).write_text(text, encoding="utf-8", newline="\n")

    def build(self, **changes):
        options = dict(jobs=2, threads=2, store_root=self.store, dest=self.dest)
        return graph.build(self.root, self.lean, self.dirs, self.targets, **{**options, **changes})

    def test_provisional_library_never_reaches_strict_store(self):
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        missing = {}
        sketch = self.build(drafts=missing)
        self.assertEqual(sketch["scope"], "declarations")
        self.assertEqual(missing, {"Demo.Base": [2]})
        self.assertFalse(self.store.exists())
        self.assertFalse(from_cache.active(self.root, self.dest))
        self.assertTrue(from_cache.active(self.root, self.dest, provisional=True))
        with self.assertRaisesRegex(ValueError, "fresh isolated"):
            self.build(drafts={})
        with self.assertRaisesRegex(ValueError, "sorry"):
            self.build()
        self.assertFalse(self.store.exists())

    def test_recover_preserves_statements_and_returns_a_checked_repair(self):
        bad = ("module\npublic theorem stable (n : Nat) : n = n := by\n"
               "  exact missingLemma n\npublic theorem β : True := by exact False.elim\n")
        self.write("Base", bad)
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem left (n : Nat) : n = n := by exact unknown n\n")
        out = self.root / "recovery"
        with patch.object(graph, "BASE", self.store):
            result = recover.run(["Demo.Both"], self.root, out, portable=True)
            self.assertEqual(result["isolated"], 3)
            self.assertEqual(result["open_modules"], 2)
            self.assertFalse(self.store.exists())
            self.assertEqual(Path("Demo/Base.lean").read_text("utf-8"), bad)
            plans = json.loads((out / "attempts/Demo/Base.plan.json").read_text("utf-8"))
            self.assertEqual(plans, {"2": "by\n  exact missingLemma n", "3": "by exact False.elim"})
            errors = json.loads((out / "recovery.json").read_text("utf-8"))["failures"]["Demo.Base"]
            self.assertEqual([e["original_line"] for e in errors], [2, 4])
            os.chdir(out / "draft")
            fixed = port.run(["Demo.Both"], self.root, out / "checked", portable=True,
                             fix=True, plans=[out / "attempts"])
            self.assertTrue(fixed["ok"], fixed)
            self.assertEqual(fixed["audit"]["declarations"], 5)
            checked = (out / "checked/project/Demo/Base.lean").read_text("utf-8")
            self.assertIn("public theorem β : True :=", checked)
            self.assertNotIn("sorry", checked)

    def test_recover_stops_on_failures_outside_proofs_and_skips_healthy_inputs(self):
        out = self.root / "recovery"
        with patch.object(graph, "BASE", self.store):
            result = recover.run(["Demo.Base"], self.root, out, portable=True)
            self.assertEqual(result["isolated"], 0)
            self.assertFalse(out.exists())
            for broken in ("public def x : Nat := False", "public theorem β : missingType := by rfl"):
                self.write("Base", self.base.replace("Eq.refl n", "by exact unknown n") + broken + "\n")
                with self.assertRaisesRegex(ValueError, "manual inspection"):
                    recover.run(["Demo.Base"], self.root, out, portable=True)
                self.assertFalse(out.exists())
                self.assertFalse(self.store.exists())

    def test_port_allows_downstream_work_then_requires_official_rebuild(self):
        self.write("Base", "module\npublic theorem basis (p q : Prop) (hp : p) (hq : q) : q ∧ p := by sorry\n")
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem via (p q : Prop) (hp : p) (hq : q) : q ∧ p := basis p q hp hq\n")
        self.write("Both", "module\npublic import Demo.Left\n"
                   "public theorem finishIt (p q : Prop) (hp : p) (hq : q) : q ∧ p := by sorry\n")
        donor = self.root / "prior.lean"
        donor.write_text("theorem finishIt (p q : Prop) (hp : p) (hq : q) : q ∧ p := via p q hp hq\n",
                         encoding="utf-8")
        out = self.root / "result"
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Both"], self.root, out, donor=donor, portable=True, jobs=2)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["transferred"], 1)
        self.assertEqual(result["audit"]["modules"], 3)
        self.assertEqual(result["audit"]["declarations"], 3)
        self.assertEqual(len((out / "stream.jsonl").read_text("utf-8").splitlines()), 2)
        self.assertIsNone(result["first_open_s"])
        self.assertEqual(len(list(self.store.glob("*/*/record.json"))), 3)
        self.assertIn("via p q", (out / "project/Demo/Both.lean").read_text("utf-8"))
        self.assertFalse((out / "project/Demo/Inside.lean").exists())
        self.assertIn("sorry", (self.root / "Demo/Both.lean").read_text("utf-8"))

    def test_port_open_branches_generate_no_finished_project(self):
        self.write("Base", "module\npublic theorem basis (p : Prop) : p := by sorry\n")
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem later (p : Prop) : p ∧ p := by sorry\n")
        out = self.root / "attempt"
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Left"], self.root, out, portable=True, jobs=2)
        self.assertFalse(result["ok"])
        self.assertEqual(result["scope"], "provisional_proofs")
        self.assertIn("Demo.Base", result["ready"])
        self.assertFalse((out / "project").exists())
        self.assertFalse(self.store.exists())

    def test_reuse_one_slot_for_successive_live_modules(self):
        from broker import Pool
        import trial
        imports = ""
        modules = ["Base", "Left", "Last"]
        for i, mod in enumerate(modules):
            self.write(mod, f"module\n{imports}public def copy{i} : List Nat → List Nat\n"
                       f"  | [] => []\n  | x :: xs => x :: copy{i} xs\n"
                       f"public theorem restored{i} (xs : List Nat) : copy{i} xs = xs := by sorry\n")
            imports = f"public import Demo.{mod}\n"
        out = self.root / "live"
        prior = port.FirstPass.publish
        def finish_each(owner, mod, *args, **kwargs):
            prior(owner, mod, *args, **kwargs)
            i = modules.index(mod.split(".")[-1])
            body = f"by\n  induction xs with\n  | nil => rfl\n  | cons a l ih => simp [copy{i}, ih]"
            edits = {mod: {str(5 + int(i > 0)): body}}
            result = trial.run(out, edits, self.root / f"done{i}",
                               send=lambda request: service.submit(request).result())
            self.assertTrue(result["ok"])
        with patch.object(graph, "BASE", self.store), patch.object(port.FirstPass, "publish", finish_each):
            service = Pool(cache=self.root, portable=True, workers=1)
            try:
                status = service.request(op="port", targets=["Demo.Last"], cache=str(self.root),
                                         out=str(out), jobs=1, split=False, budget=8000)
                self.assertTrue(status["ok"], status)
                counter = service.workspace.pool.stats()
                self.assertEqual(counter["adopted"], 3)
                self.assertEqual(counter["starts"], 3)
                self.assertEqual(counter["handovers"], 2)
                self.assertEqual(len(service.workspace.pool.pool), 1)
                self.assertFalse(self.store.exists())
            finally:
                service.close()

    def test_downstream_search_can_finish_first_but_reports_wait(self):
        self.write("Base", "module\npublic theorem missing (p : Prop) : p := by sorry\n")
        self.write("Left", "module\npublic import Demo.Base\n")
        self.write("Leaf", "module\npublic import Demo.Left\n"
                   "public theorem child (p : Prop) : p ∧ p := by sorry\n")
        out = self.root / "early"
        finished = threading.Event()
        prior = port.FirstPass.publish
        def publish(owner, mod, *args, **kwargs):
            if mod == "Demo.Base":
                self.assertTrue(finished.wait(80))
            prior(owner, mod, *args, **kwargs)
            if mod == "Demo.Leaf":
                self.assertFalse((out / "stream.jsonl").exists())
                finished.set()
        with patch.object(graph, "BASE", self.store), patch.object(port.FirstPass, "publish", publish):
            result = port.run(["Demo.Leaf"], self.root, out, portable=True, jobs=2)
        self.assertFalse(result["ok"])
        rows = [json.loads(x) for x in (out / "stream.jsonl").read_text("utf-8").splitlines()]
        self.assertEqual([r["entry"]["module"] for r in rows], ["Demo.Base", "Demo.Leaf"])
        self.assertEqual(rows[1]["waiting_on"], ["Demo.Base"])
        self.assertEqual(result["blocked_by"]["Demo.Leaf"], ["Demo.Base"])
        self.assertFalse(self.store.exists())

    def test_port_visits_all_positions_in_a_large_module(self):
        count = 261
        text = "module\n" + "".join(
            f"public theorem trial{i} (n : Nat) : n = n := by sorry\n" for i in range(count))
        self.write("Large", text + "public theorem tail (p : Prop) : p := by sorry\n")
        out = self.root / "result"
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Large"], self.root, out, portable=True, jobs=1)
        self.assertFalse(result["ok"])
        info = json.loads((out / "summary.json").read_text("utf-8"))["modules"][0]
        self.assertEqual((info["remaining"], info["skipped"], info["positions"], info["bodies"]),
                         (1, 0, 1, count))
        self.assertFalse((out / "project").exists())

    def test_port_rejects_extra_axioms_at_the_final_boundary(self):
        self.write("Base", "module\npublic axiom unchecked : True\npublic theorem got : True := by sorry\n")
        out = self.root / "attempt"
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Base"], self.root, out, portable=True, jobs=1)
        self.assertFalse(result["ok"])
        self.assertIn("unchecked", result["audit"]["violations"])
        self.assertFalse((out / "project").exists())

    def test_live_port_reuses_only_identical_requests_in_a_verified_graph(self):
        from broker import Pool
        self.write("Base", "module\npublic theorem unknownFact (p : Prop) : p := by sorry\n")
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem later (p : Prop) : p ∧ p := by sorry\n")
        donor = self.root / "earlier.lean"
        donor.write_text("theorem unrelated : True := trivial\n", "utf-8")
        with patch.object(graph, "BASE", self.store):
            service = Pool(cache=self.root, portable=True, workers=1)
            def go(folder, plans=None):
                reply = service.request(op="port", targets=["Demo.Left"], jobs=1,
                                        cache=str(self.root), budget=8000, split=False,
                                        out=str(self.root / folder), donor=str(donor),
                                        plans=[plans] if plans else [])
                self.assertTrue(reply["ok"], reply)
                return reply["report"]
            try:
                first = go("first")
                self.assertFalse(first["ok"])
                self.assertEqual(first["searched"], 2)
                packet = brief.packet(self.root / "first", limit=1)
                self.assertEqual(packet["modules"][0]["module"], "Demo.Base")
                self.assertEqual(packet["modules"][0]["downstream"], 1)
                self.assertEqual(packet["next_offset"], 1)
                self.assertLess(first["first_open_s"], first["seconds"])
                with patch.object(port, "run", return_value={"ok": True}) as check:
                    with patch("engine.addresses", side_effect=AssertionError("Used active service")):
                        result = port.main(["Demo.Left", "--cache", str(self.root), "--isolated",
                                            "--out", str(self.root / "separate")])
                    self.assertEqual(result, 0)
                    check.assert_called_once()
                workspace = service.workspace.temp
                edit = self.root / "first/Demo/Left.plan.json"
                edit.write_text(json.dumps({"3": "by exact ⟨unknownFact p, unknownFact p⟩"}), "utf-8")
                second = go("second", "first")
                self.assertTrue(second["warm"])
                self.assertEqual((second["reused_drafts"], second["searched"]), (1, 1))
                self.assertEqual(second["complete"], 1)
                self.assertFalse(second["ok"])
                self.assertFalse((self.root / "second/project").exists())
                third = go("third", "second")
                self.assertEqual((third["attempts"], third["searched"]), (0, 0))
                donor.write_text("theorem somethingElse : True := trivial\n", "utf-8")
                self.assertEqual(go("fourth", "third")["searched"], 2)
                self.write("Left", "module\npublic import Demo.Base\n"
                           "public theorem later (p : Prop) : p ∨ p := by sorry\n")
                fifth = go("fifth")
                self.assertFalse(fifth["warm"])
                self.assertTrue(fifth["resumed"])
                self.assertEqual((fifth["searched"], fifth["reused_drafts"]), (1, 1))
                self.assertFalse(workspace.exists())
                workspace = service.workspace.temp
            finally:
                service.close()
            self.assertFalse(workspace.exists())
            self.assertFalse(self.store.exists())

    def test_live_trial_finishes_while_port_is_busy_and_requires_integration(self):
        from broker import Pool
        import trial
        import threading
        text = ("module\npublic def copyList : List Nat → List Nat\n"
                "  | [] => []\n  | x :: xs => x :: copyList xs\n"
                "public theorem copy_eq (xs : List Nat) : copyList xs = xs := by\n  sorry\n")
        self.write("Base", text)
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem later (xs : List Nat) : copyList xs = xs := copy_eq xs\n")
        published, finish = threading.Event(), threading.Event()
        original = port.FirstPass.publish
        def pause(*args, **kwargs):
            original(*args, **kwargs)
            published.set()
            self.assertTrue(finish.wait(90))
        with patch.object(graph, "BASE", self.store), patch.object(port.FirstPass, "publish", pause):
            service = Pool(cache=self.root, portable=True, workers=1)
            args = dict(op="port", targets=["Demo.Left"], jobs=1,
                        cache=str(self.root), budget=8000, split=False)
            try:
                scan = service.submit(dict(args, out=str(self.root / "scan")))
                self.assertTrue(published.wait(90))
                self.assertTrue(brief.packet(Path("scan"))["partial"])
                def attempt(run, out, proof):
                    return trial.run(Path(run), {"Demo.Base": {"6": proof}}, Path(out),
                                     send=lambda request: service.submit(request).result())
                wrong = attempt("scan", "wrong", "by rfl")
                self.assertFalse(wrong["ok"])
                self.assertEqual(wrong["scope"], "provisional_trial")
                detail = brief.packet(Path("wrong"), attempts=True)["modules"][0]["goals"][0]
                self.assertEqual(detail["attempt"]["body"], "by rfl")
                proof = "by\n  induction xs with\n  | nil => rfl\n  | cons a l ih => simp [copyList, ih]"
                done = attempt("wrong", "done", ["by rfl", proof])
                self.assertTrue(done["ok"], done)
                self.assertFalse(scan.done())
                self.assertFalse(Path("done/project").exists())
                self.assertFalse(self.store.exists())
                empty = prebuild.run(["Demo.Left"], self.root, [Path("wrong")])
                self.assertEqual((empty["modules"], empty["deferred"]), (0, 2))
                early = prebuild.run(["Demo.Left"], self.root, [Path("done")])
                self.assertEqual((early["compiled"], early["proposed"]), (2, 1))
                self.assertFalse(scan.done())
                finish.set()
                report = scan.result(timeout=90)["report"]
                self.assertEqual(report["remaining"], 1)
                self.assertEqual(service.workspace.pool.stats()["adopted"], 1)
                self.assertEqual(service.workspace.pool.stats()["starts"], 1)
                checked = service.request(**args, plans=["done"], out=str(self.root / "checked"))
                self.assertTrue(checked["report"]["ok"], checked)
                self.assertEqual(checked["report"]["audit"]["reused"], 2)
                self.assertIn("induction", Path("checked/project/Demo/Base.lean").read_text("utf-8"))
                self.assertEqual(Path("Demo/Base.lean").read_text("utf-8"), text)
                self.write("Base", text+"-- changed\n")
                with self.assertRaisesRegex(ValueError, "Stale"):
                    attempt("scan", "stale", proof)
                self.write("Base", text)
                service.release_workspace()
                with self.assertRaisesRegex(ValueError, "ended"):
                    attempt("scan", "stale", proof)
            finally:
                finish.set()
                service.close()

    def test_live_build_rejects_replaced_imports_before_compiling(self):
        self.write("Base", self.base)
        self.write("Top", "module\npublic import Demo.Base\npublic theorem t : True := by sorry\n")
        lean, dirs = from_cache.paths(self.root, self.root)
        class EditedHeader:
            pending = {"Demo.Top"}
            def poll(self, *args):
                return {"Demo.Top": "module\npublic theorem t : True := by trivial\n"}, True
        dest = self.root / "isolated"
        with self.assertRaisesRegex(ValueError, "Imports changed"):
            graph.build(self.root, lean, dirs, ["Demo.Top"], jobs=1, dest=dest,
                        store_root=self.store, follow=EditedHeader())
        self.assertFalse(dest.exists())
        self.assertFalse(self.store.exists())

    def test_follow_starts_upstream_before_the_scan_ends(self):
        from broker import Pool
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem left (n : Nat) : n = n := by sorry\n")
        folder, dest = self.root / "scan", self.root / "integrated"
        paused, proceed, ready = threading.Event(), threading.Event(), threading.Event()
        publish, poll = port.FirstPass.publish, prebuild.Follow.poll

        def pause(owner, module, *args, **kwargs):
            publish(owner, module, *args, **kwargs)
            if module == "Demo.Base":
                paused.set()
                self.assertTrue(proceed.wait(90))

        def record(feed, reused, compiled):
            result = poll(feed, reused, compiled)
            if compiled and not ready.is_set():
                self.assertEqual(set(feed.pending), {"Demo.Left"})
                ready.set()
            return result

        targets = ["Demo.Left"]
        service = Pool(cache=self.root, portable=True, workers=1)
        self.addCleanup(service.close)
        with patch.object(graph, "BASE", self.store), patch.object(port.FirstPass, "publish", pause), \
                patch.object(prebuild.Follow, "poll", record), ThreadPoolExecutor(max_workers=1) as clients:
            scan = service.submit(dict(op="port", targets=targets, jobs=1, cache=str(self.root),
                                       budget=8000, split=False, out=str(folder)))
            try:
                self.assertTrue(paused.wait(90))
                end = clients.submit(prebuild.run, targets, self.root, out=dest, follow=folder, idle=90)
                self.assertTrue(ready.wait(60))
                self.assertFalse((folder / "port.json").exists())
                self.assertFalse(dest.exists())
            finally:
                proceed.set()
            self.assertTrue(scan.result(timeout=90)["report"]["ok"])
            answer = end.result(timeout=90)
            self.assertTrue(answer["ok"], answer)
            self.assertEqual(answer["prebuilt"]["compiled"], 1)
            self.assertEqual(answer["audit"]["compiled"] + answer["audit"]["reused"], 2)
            self.assertEqual(answer["proposed"], 2)
            self.assertNotIn("sorry", (dest / "Demo/Left.lean").read_text("utf-8"))

    def test_three_writers_in_one_module(self):
        from broker import Pool
        import trial
        module = "Demo.Shared"
        folder = self.root / "shared"
        lines, text = {}, "module\n"
        for i in range(6):
            text += (f"public def copy{i} : List Nat → List Nat\n"
                     f"  | [] => []\n  | x :: xs => x :: copy{i} xs\n"
                     f"public theorem result{i} (l : List Nat) : copy{i} l = l := by sorry\n")
            lines[text.count("\n")] = (f"by\n  induction l with\n  | nil => rfl\n"
                                        f"  | cons x xs ih => simp [copy{i}, ih]")
        self.write("Shared", text)
        with patch.object(graph, "BASE", self.store):
            pool = Pool(cache=self.root, portable=True, workers=1)
            self.addCleanup(pool.close)
            out = pool.request(op="port", targets=[module], jobs=1, cache=str(self.root),
                               budget=8000, split=False, out=str(folder))
            self.assertEqual(out["report"]["remaining"], len(lines))
            original = trial.run

            def attempt(*args, **kwargs):
                return original(*args, **kwargs, send=lambda req: pool.submit(req).result())

            def take(i):
                return work.run(folder, worker=str(i), share_file=True, limit=2, compact=True)

            barrier = threading.Barrier(3)

            def give(assignment):
                body = {str(n): lines[n] for n in assignment["lines"]}
                if str(max(lines)) in body:
                    body[str(max(lines))] = "by rfl"
                barrier.wait(timeout=15)
                return work.run(folder, submit_ticket=assignment["ticket"], edits=body,
                                limit=2, compact=True)

            with patch.object(trial, "run", attempt), ThreadPoolExecutor(max_workers=3) as clients:
                tasks = list(clients.map(take, range(3)))
                tickets = [item["assignment"] for item in tasks]
                self.assertCountEqual([n for task in tickets for n in task["lines"]], list(lines))
                for item in tasks:
                    shown = [g["line"] for g in item["packet"]["modules"][0]["goals"]]
                    self.assertEqual(shown, item["assignment"]["lines"])
                self.assertIsNone(work.run(folder, worker="whole")["assignment"])
                self.assertIsNone(take(4)["assignment"])
                with self.assertRaisesRegex(ValueError, "assigned"):
                    work.run(folder, submit_ticket=tickets[0]["ticket"],
                             edits={str(tickets[1]["lines"][0]): "by rfl"})
                replies = list(clients.map(give, tickets))
                open_tasks = [r for r in replies if r["assignment"]]
                self.assertEqual(len(open_tasks), 1)
                todo = open_tasks[0]["assignment"]
                self.assertEqual(todo["lines"], [max(lines)])
                for old in tickets:
                    with self.assertRaisesRegex(ValueError, "Stale"):
                        work.run(folder, release=old["ticket"])
                final = work.run(folder, submit_ticket=todo["ticket"],
                                 edits={str(max(lines)): lines[max(lines)]})
                self.assertEqual(final["open_positions"], 0)
                self.assertEqual(final["active"], 0)
            work.run(folder, export=self.root / "bundle")
            check = prebuild.run([module], self.root, [self.root / "bundle", folder], out=self.root / "final")
            self.assertTrue(check["ok"], check)
            for value in lines.values():
                self.assertIn(value, (self.root / "final/Demo/Shared.lean").read_text("utf-8"))
            self.assertEqual((self.root / "Demo/Shared.lean").read_text("utf-8"), text)

    def test_grouped_work_rechecks_every_attempt(self):
        from broker import Pool
        import trial
        for mod in ("Left", "Right"):
            self.write(mod, f"module\npublic def copy{mod} : List Nat → List Nat\n"
                       f"  | [] => []\n  | x :: xs => x :: copy{mod} xs\n"
                       f"public theorem result{mod} (l : List Nat) : copy{mod} l = l := by sorry\n")
        folder = self.root / "open"
        targets = ["Demo.Left", "Demo.Right"]
        with patch.object(graph, "BASE", self.store):
            pool = Pool(cache=self.root, portable=True, workers=2)
            try:
                out = pool.request(op="port", targets=targets, jobs=2, cache=str(self.root),
                                   budget=8000, split=False, out=str(folder))
                self.assertEqual(out["report"]["remaining"], 2)
                original = trial.run
                def attempt(*args, **kwargs):
                    return original(*args, **kwargs, send=lambda req: pool.submit(req).result())
                with patch.object(trial, "run", attempt):
                    req = work.run(folder, worker="author", group=2)
                    ticket = req["assignment"]["ticket"]
                    self.assertEqual(req["assignment"]["modules"], targets)
                    def solution(side):
                        return {"5": f"by\n  induction l with\n  | nil => rfl\n  | cons x xs ih => simp [copy{side}, ih]"}
                    wrong = solution("Right")["5"].replace("simp [copyRight, ih]", "rfl")
                    submitted = {"Demo.Left": solution("Left"), "Demo.Right": {"5": wrong}}
                    partial = work.run(folder, submit_ticket=ticket, edits=submitted, source=True, compact=True)
                    self.assertEqual(partial["last"]["modules"], {"Demo.Left": 0, "Demo.Right": 1})
                    self.assertEqual(partial["assignment"]["modules"], ["Demo.Right"])
                    self.assertTrue(partial["packet"]["same_modules"])
                    self.assertNotIn("source", partial["packet"]["modules"][0])
                    self.assertTrue(all("signature" not in v for v in partial["packet"]["facts"]))
                    full = work.run(folder, worker="author", source=True)
                    self.assertIn("source", full["packet"]["modules"][0])
                    self.assertEqual(full["assignment"], partial["assignment"])
                    self.assertEqual(full["packet"]["modules"][0]["goals"],
                                     partial["packet"]["modules"][0]["goals"])
                    with self.assertRaisesRegex(ValueError, "Stale"):
                        work.run(folder, submit_ticket=ticket, edits=submitted)
                    started = threading.Event()
                    poll = prebuild.Follow.poll
                    def observe(feed, reused, compiled):
                        result = poll(feed, reused, compiled)
                        if compiled and not started.is_set():
                            self.assertEqual(set(feed.pending), {"Demo.Right"})
                            started.set()
                        return result

                    with patch.object(prebuild.Follow, "poll", observe), ThreadPoolExecutor(1) as worker:
                        check = worker.submit(prebuild.run, targets, self.root, follow=folder,
                                              out=self.root / "streamed", idle=30)
                        self.assertTrue(started.wait(30))
                        done = work.run(folder, submit_ticket=partial["assignment"]["ticket"],
                                        edits={"Demo.Right": {"5": [[4, 1, "  | cons x xs ih => simp [copyRight, ih]"]]}})
                        report = check.result(timeout=120)
                    self.assertTrue(report["ok"], report)
                    self.assertEqual(report["prebuilt"]["modules"], 1)
                    self.assertEqual(report["audit"]["reused"], 0)
                    self.assertEqual(report["audit"]["compiled"], 2)
                    self.assertIsNone(done["assignment"])
            finally:
                pool.close()
            work.run(folder, export=self.root / "bundle")
            final = prebuild.run(targets, self.root, [self.root / "bundle", folder], out=self.root / "final")
            self.assertTrue(final["ok"], final)
            self.assertEqual(final["modules"], 2)
            for m in ("Left", "Right"):
                rel = Path(f"Demo/{m}.lean")
                self.assertEqual((self.root / "streamed" / rel).read_bytes(),
                                 (self.root / "final" / rel).read_bytes())

    def test_finish_after_a_live_submission_without_repeating_port(self):
        from broker import Pool
        import trial
        source = ("module\npublic def myId : List Nat → List Nat\n"
                  "  | [] => []\n  | x :: xs => x :: myId xs\n"
                  "public theorem restore (xs : List Nat) : myId xs = xs := by sorry\n")
        self.write("Base", source)
        folder = self.root / "scan"
        with patch.object(graph, "BASE", self.store):
            service = Pool(cache=self.root, portable=True, workers=1)
            try:
                response = service.request(op="port", targets=["Demo.Base"], jobs=1, cache=str(self.root),
                                           budget=8000, split=False, out=str(folder))
                self.assertEqual(response["report"]["remaining"], 1)
                original = trial.run
                def direct(*args, **kwargs):
                    return original(*args, **kwargs, send=lambda request: service.submit(request).result())
                with patch.object(trial, "run", direct):
                    ticket = work.run(folder, worker="writer")["assignment"]["ticket"]
                    bad = work.run(folder, submit_ticket=ticket, edits={"5": "by rfl"})
                    self.assertEqual(bad["last"]["remaining"], 1)
                    goal = bad["packet"]["modules"][0]["goals"][0]
                    self.assertEqual(goal["attempt"]["body"], "by rfl")
                    with self.assertRaisesRegex(ValueError, "timed out"):
                        prebuild.run(["Demo.Base"], self.root, out=self.root / "early", follow=folder, idle=1)
                    self.assertFalse((self.root / "early").exists())
                    with self.assertRaisesRegex(ValueError, "Stale"):
                        work.run(folder, submit_ticket=ticket, edits={"5": "by rfl"})
                    proof = "by\n  induction xs with\n  | nil => rfl\n  | cons a l ih => simp [myId, ih]"
                    good = work.run(folder, submit_ticket=bad["assignment"]["ticket"], edits={"5": proof})
                    self.assertTrue(good["last"]["complete"])
                    self.assertIsNone(good["assignment"])
            finally:
                service.close()
            export = self.root / "export"
            result = work.run(folder, export=export)
            self.assertEqual(result["complete"], 1)
            out = self.root / "release"
            with self.assertRaisesRegex(ValueError, "Open dependencies"):
                prebuild.run(["Demo.Base"], self.root, [folder], out=out)
            self.assertFalse(out.exists())
            final = prebuild.run(["Demo.Base"], self.root, [export, folder], out=out)
            self.assertTrue(final["ok"], final)
            self.assertEqual(final["scope"], "official_project_axioms")
            self.assertIn("induction", (out / "Demo/Base.lean").read_text("utf-8"))
            self.assertEqual(Path("Demo/Base.lean").read_text("utf-8"), source)
            with self.assertRaises(FileExistsError):
                prebuild.run(["Demo.Base"], self.root, [export], out=out)

    def test_finish_preserves_the_axiom_gate(self):
        self.write("Base", "module\npublic axiom forbidden : True\npublic theorem bad : True := forbidden\n")
        with patch.object(graph, "BASE", self.store):
            out = self.root / "release"
            report = prebuild.run(["Demo.Base"], self.root, out=out)
            self.assertFalse(report["ok"])
            self.assertIn("forbidden", report["audit"]["violations"])
            self.assertFalse(out.exists())

    def test_prebuild_stops_at_open_parents_and_checks_exact_results(self):
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        self.write("Left", "module\npublic import Demo.Base\n"
                   "public theorem waiting (p : Prop) : p := by sorry\n")
        self.write("Both", "module\npublic import Demo.Left\npublic import Demo.Right\n"
                   "public theorem later (p : Prop) : p := waiting p\n")
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Both"], self.root, Path("scan"), portable=True)
            self.assertFalse(result["ok"])
            before = prebuild.run(["Demo.Both"], self.root)
            self.assertEqual(before["deferred"], 4)
            early = prebuild.run(["Demo.Both"], self.root, [Path("scan")])
            self.assertEqual((early["modules"], early["compiled"], early["deferred"]), (2, 2, 2))
            self.assertEqual(len(list(self.store.glob("*/*/record.json"))), 2)
            self.assertEqual(prebuild.run(["Demo.Both"], self.root, [Path("scan")])["reused"], 2)
            Path("scan/Demo/Base.plan.json").write_text('{"2":"by sorry"}', "utf-8")
            with self.assertRaisesRegex(ValueError, "Changed proof plan"):
                prebuild.run(["Demo.Both"], self.root, [Path("scan")])

    def test_port_checkpoint_recovers_only_matching_imports_and_plans(self):
        targets = ["Demo.Both"]
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        for mod in ("Left", "Right"):
            self.write(mod, "module\npublic import Demo.Base\n"
                       f"public theorem {mod.lower()} (n : Nat) : n = n := by sorry\n")
        self.write("Both", "module\npublic import Demo.Left\npublic import Demo.Right\n"
                   "public theorem finalGoal (p : Prop) : p := by sorry\n")
        def run(dest, **kwargs):
            return port.run(targets, self.root, self.root / dest, portable=True, jobs=2, **kwargs)
        state = self.root / "state"
        with patch.object(graph, "BASE", self.store):
            original = run("state", checkpoint=True)
            self.assertEqual(original["searched"], 4)
            self.assertFalse(original["resumed"])
            (state / "Demo/Left.plan.json").write_text('{"3":"Eq.symm (stable n)"}', "utf-8")
            replay = run("again", resume=state)
            self.assertEqual((replay["searched"], replay["reused"], replay["attempts"]), (0, 4, 0))
            self.assertEqual(len((self.root / "again/stream.jsonl").read_text("utf-8").splitlines()), 4)
            self.assertEqual(replay["ready"], ["Demo.Both"])
            changed = run("plans", plans=[state], resume=state)
            self.assertEqual((changed["searched"], changed["reused_drafts"]), (1, 3))
            self.assertIn("Eq.symm", (self.root / "plans/Demo/Left.plan.json").read_text("utf-8"))
            self.write("Base", self.base.replace("stable", "renamed").replace("Eq.refl n", "by sorry"))
            updated = run("updated", resume=state)
            self.assertEqual((updated["searched"], updated["reused"]), (4, 0))
            self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
            checkpoint = state / "checkpoint"
            (checkpoint / "declarations/Demo/Base.olean").write_bytes(b"broken")
            with self.assertRaisesRegex(ValueError, "Invalid draft checkpoint"):
                run("damage", resume=state)
            meta = checkpoint / "state.json"
            state_data = json.loads(meta.read_text("utf-8"))
            meta.write_text(json.dumps(dict(state_data, previous={})), "utf-8")
            with self.assertRaisesRegex(ValueError, "Invalid draft checkpoint"):
                run("bad-state", resume=state)
        self.assertFalse(self.store.exists())

    def test_port_reports_independent_errors_and_reuses_sound_siblings(self):
        # A declaration fails in a staged module and in a conventional module.
        # The independent branch is complete, which must never publish the whole tree.
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        left = Path("Demo/Left.lean").read_text("utf-8")
        right = Path("Demo/Right.lean").read_text("utf-8")
        self.write("Left", left.replace("public theorem", "set_option autoImplicit false\npublic theorem")
                   .replace("n : Nat", "n : BadType").replace("stable n", "by sorry"))
        self.write("Right", right.replace("stable n", "missing n"))
        with patch.object(graph, "BASE", self.store):
            first = self.root / "broken"
            result = port.run(self.targets, self.root, first, portable=True, checkpoint=True, jobs=2)
            self.assertFalse(result["ok"])
            self.assertEqual(result["scope"], "incomplete_draft")
            self.assertEqual(set(result["declaration_errors"]), {"Demo.Left", "Demo.Right"})
            self.assertIn("BadType", result["declaration_errors"]["Demo.Left"])
            self.assertEqual(result["deferred"], ["Demo.Both", "Demo.Old"])
            self.assertEqual(result["complete"], 1)
            self.assertFalse((first / "project").exists())
            packet = brief.packet(first)
            self.assertTrue(packet["partial"])
            self.assertEqual(packet["errors"], 2)
            state = port.Snapshot.load(first)
            self.assertEqual(set(state.record["units"]), {"Demo.Base", "Demo.Inside"})
            self.assertFalse(self.store.exists())
            self.write("Left", left)
            self.write("Right", right)
            out = self.root / "fixed"
            fixed = port.run(self.targets, self.root, out, portable=True, resume=first, jobs=2)
            self.assertTrue(fixed["ok"], fixed)
            self.assertEqual((fixed["reused"], fixed["reused_drafts"], fixed["searched"]), (2, 1, 0))
            self.assertTrue((out / "project/Demo/Old.lean").exists())
            self.assertFalse((first / "project").exists())

    def test_port_reports_errors_before_first_hole(self):
        self.write("Base", "module\npublic def broken : Nat := False\n")
        out = self.root / "broken"
        with patch.object(graph, "BASE", self.store):
            answer = port.run(self.targets, self.root, out, portable=True, checkpoint=True)
        self.assertFalse(answer["ok"])
        self.assertEqual(answer["files"], 0)
        self.assertEqual(answer["errors"], 1)
        self.assertEqual(len(answer["deferred"]), 5)
        self.assertEqual(brief.packet(out)["modules"], [])
        self.assertFalse((out / "project").exists())

    def test_port_checkpoint_still_requires_upstream_proof(self):
        self.write("Base", "module\npublic axiom unsupported : True\n"
                   "public theorem finalGoal (p : Prop) (h : p) : p := by sorry\n")
        with patch.object(graph, "BASE", self.store):
            state = self.root / "state"
            args = ["Demo.Base", "--cache", str(self.root), "--portable", "--isolated"]
            self.assertEqual(port.main([*args, "--checkpoint", "--out", str(state)]), 1)
            self.assertEqual(port.main([*args, "--resume", str(state), "--out", "next"]), 1)
            replay = json.loads(Path("next/port.json").read_text("utf-8"))
            self.assertEqual(replay["searched"], 0)
            self.assertIn("unsupported", replay["audit"]["violations"])
            self.assertFalse(Path("next/project").exists())

    def test_kernel_replay_rejects_stale_dependent_proof(self):
        import audit
        import shutil
        self.write("Base", "module\n@[expose] public def count : Nat := 4\n")
        self.write("Left", "module\npublic import Demo.Base\npublic theorem test : count = 4 := rfl\n")
        self.targets = ["Demo.Left"]
        self.build()
        saved = self.root / "preserved"
        shutil.copytree(self.dest, saved)
        manifest = json.loads((saved / "inputs.json").read_text("utf-8"))
        dirs = [self.dirs[0], saved]
        result = audit.kernel_replay(self.lean, dirs, self.targets, manifest)
        self.assertTrue(result["ok"])
        self.assertGreater(result["branches"], 0)
        self.write("Base", "module\n@[expose] public def count : Nat := 5\n")
        self.targets = ["Demo.Base"]
        self.build()
        for path in (self.dest / "Demo").glob("Base.*"):
            shutil.copyfile(path, saved / "Demo" / path.name)
        # Directly exercise the kernel even though the graph hash also detects this change.
        with self.assertRaisesRegex(ValueError, "replay failed"):
            audit.kernel_replay(self.lean, dirs, ["Demo.Left"], manifest)

    def test_kernel_replay_checks_shared_dag_and_duplicate_theorems(self):
        import audit
        self.write("Base", "module\n@[expose] public def hub := 7\n")
        for side in ("Left", "Right"):
            body = ("module\npublic import Demo.Base\n"
                    "public theorem repeated : hub = 7 := rfl\n")
            for i in range(4):
                term = f"branch{side}{i}"
                body += (f"@[expose] public def {term} := hub + {i}\n"
                         f"public theorem {term}Law : {term} = hub + {i} := rfl\n"
                         f"public theorem {term}Result : {term} = hub + {i} := {term}Law\n")
            self.write(side, body)
        self.targets = ["Demo.Left", "Demo.Right"]
        self.build()
        record = json.loads((self.dest / "inputs.json").read_text("utf-8"))
        report = audit.kernel_replay(self.lean, [self.dirs[0], self.dest], self.targets, record)
        self.assertTrue(report["ok"], report)
        self.assertEqual(report["duplicates"], 1)
        self.assertEqual(report["branches"], 4)
        self.assertGreaterEqual(report["checked"], 27)
        self.assertGreaterEqual(report["theorems"], 18)
        self.assertGreaterEqual(report["common"], 1)

    def test_kernel_replay_checks_imports_private_proofs_and_axioms(self):
        import audit
        self.write("Base", "module\npublic inductive Flag where | yes | no\n"
                   "public theorem stable (n : Nat) : n = n := rfl\n"
                   "private theorem hidden : Flag.yes = Flag.yes := rfl\n")
        with patch.object(graph, "BASE", self.store):
            self.build()
            record = json.loads((self.dest / "inputs.json").read_text("utf-8"))
            dirs = [self.dirs[0], self.dest]
            report = audit.kernel_replay(self.lean, dirs, self.targets, record)
            self.assertTrue(report["ok"], report)
            self.assertEqual(report["modules"], 6)
            self.assertGreaterEqual(report["theorems"], 7)
            self.assertGreater(report["checked"], report["theorems"])
            with self.assertRaisesRegex(ValueError, "strictly compiled"):
                audit.kernel_replay(self.lean, dirs, self.targets, dict(record, provisional=True))
            with self.assertRaisesRegex(ValueError, "replay failed"):
                audit.kernel_replay(self.lean, dirs, ["Demo.Base"], dict(record, targets=["Demo.Base"]))
            self.write("Base", self.base + "private axiom addition : False\n")
            self.build()
            record = json.loads((self.dest / "inputs.json").read_text("utf-8"))
            rejected = audit.kernel_replay(self.lean, dirs, self.targets, record)
            self.assertFalse(rejected["ok"])
            self.assertIn("addition", str(rejected["violations"]))

    def test_port_replay_has_its_own_scope_and_output(self):
        self.write("Base", self.base.replace("Eq.refl n", "by sorry"))
        out = self.root / "rerun"
        with patch.object(graph, "BASE", self.store):
            result = port.run(["Demo.Both"], self.root, out, replay=True, portable=True)
        self.assertTrue(result["ok"], result)
        self.assertEqual(result["scope"], "upstream_kernel_replay")
        self.assertEqual(result["audit"]["modules"], 4)
        self.assertNotIn("sorry", (out / "replayed/Demo/Base.lean").read_text("utf-8"))
        self.assertFalse((out / "project").exists())

    def test_stage_rejects_an_error_beside_a_valid_hole(self):
        self.write("Base", "module\npublic theorem draft : True := by sorry\n"
                   "public theorem wrong : False := True.intro\n")
        out = self.root / "failed"
        with patch.object(graph, "BASE", self.store):
            status = port.main(["Demo.Base", "--cache", str(self.root), "--isolated", "--portable",
                                "--out", str(out), "--jobs", "1"])
        self.assertEqual(status, 1)
        report = json.loads((out / "port.json").read_text("utf-8"))
        self.assertFalse(report["ok"])
        self.assertEqual(report["scope"], "incomplete_draft")
        self.assertEqual((report["errors"], report["complete"], report["files"]), (1, 0, 0))
        self.assertEqual(set(report["declaration_errors"]), {"Demo.Base"})
        self.assertRegex(report["declaration_errors"]["Demo.Base"], "mismatch|False")
        self.assertFalse((out / "stream.jsonl").exists())
        self.assertFalse((out / "project").exists())
        self.assertFalse(self.store.exists())

    def test_real_exports_private_parts_and_revert(self):
        self.assertEqual(self.build()["compiled"], 6)
        baseline = json.loads((self.dest / "inputs.json").read_text("utf-8"))
        original_marker = (self.dest / "inputs.json").stat().st_mtime_ns
        with patch.object(graph, "scan", side_effect=AssertionError("unexpected Lean launch")):
            clean = self.build()
        self.assertTrue(clean["unchanged"])
        self.assertEqual(clean["reused"], 6)
        self.assertEqual(original_marker, (self.dest / "inputs.json").stat().st_mtime_ns)
        self.write("Base", self.alt)
        self.assertFalse(from_cache.active(self.root, self.dest))
        verified = {}
        self.assertTrue(from_cache.active(self.root, self.dest, verified))
        self.assertIsNone(verified[Path("Demo/Base.lean")])
        self.assertEqual(Batch(Path("."), self.dest, ["Demo.Both"], verified=verified).order,
                         ["Demo.Base", "Demo.Left", "Demo.Right", "Demo.Both"])
        recompiled = []
        edited = self.build(log=recompiled.append)
        self.assertEqual(edited["compiled"], 3)
        self.assertEqual(set(recompiled), {"Demo.Base", "Demo.Inside", "Demo.Old"})
        other = self.root / "fresh"
        self.build(dest=other, store_root=self.root / "fresh-store")
        expected = json.loads((other / "inputs.json").read_text("utf-8"))
        self.assertEqual(json.loads((self.dest / "inputs.json").read_text("utf-8"))["outputs"],
                         expected["outputs"])
        self.write("Base", self.base)
        self.assertEqual(self.build()["reused"], 6)
        self.assertEqual(json.loads((self.dest / "inputs.json").read_text("utf-8")), baseline)
        self.write("Base", self.base + "public axiom extra : False\n")
        self.assertEqual(self.build()["compiled"], 6)

    def test_growing_build_preserves_imports_and_rolls_back_new_units(self):
        events = []
        def build(*targets):
            self.targets = list(targets)
            return self.build(invalidate=lambda path, ext: events.append((path, ext)))

        build("Demo.Base")
        base = self.dest / "Demo/Base.olean"
        before = graph.stamp(base)
        original = (self.dest / "inputs.json").read_bytes()
        events.clear()
        Path("Demo/Next").mkdir()
        self.write("Next/Extra", "module\npublic import Demo.Base\n"
                   "public theorem extra : 5 = 5 := stable 5\n")
        self.write("Next/Top", "module\npublic import Demo.Next.Extra\n"
                   "public theorem finalResult : 5 = 6 := extra\n")
        with self.assertRaisesRegex(ValueError, "Demo.Next.Top failed"):
            build("Demo.Next.Top")
        self.assertEqual(original, (self.dest / "inputs.json").read_bytes())
        self.assertEqual(graph.stamp(base), before)
        self.assertFalse((self.dest / "Demo/Next/Extra.olean").exists())
        self.assertTrue(from_cache.active(self.root, self.dest))
        self.write("Next/Top", "module\npublic import Demo.Next.Extra\n"
                   "public theorem finalResult : 5 = 5 := extra\n")
        result = build("Demo.Next.Top")
        self.assertEqual((result["compiled"], result["reused"]), (1, 2))
        self.assertEqual(graph.stamp(base), before)
        self.assertNotIn((None, None), events)
        self.assertFalse(any(m == base for m, _ in events))
        self.assertTrue(from_cache.active(self.root, self.dest))
        build("Demo.Base")
        self.assertIn((None, None), events)
        self.assertFalse((self.dest / "Demo/Next/Extra.olean").exists())
        (self.dest / "Demo/Unexpected.olean").write_bytes(b"foreign")
        with self.assertRaisesRegex(ValueError, "Invalid private library output"):
            build("Demo.Next.Top")

    def test_rollback_stale_inputs_and_corrupt_artifacts(self):
        self.build()
        marker = self.dest / "inputs.json"
        initial = marker.read_bytes()
        self.write("Base", self.base + "public theorem more : True := trivial\n")
        self.write("Right", "module\npublic import Demo.Base\npublic theorem bad : False := by sorry\n")
        with self.assertRaisesRegex(ValueError, "failed"):
            self.build()
        self.assertEqual(initial, marker.read_bytes())
        self.write("Base", self.base)
        self.write("Right", "module\npublic import Demo.Base\n"
                   "public theorem right (n : Nat) : n = n := stable n\n")
        self.assertTrue(from_cache.active(self.root, self.dest))
        self.write("Base", self.alt)
        with self.assertRaisesRegex(ValueError, "changed"):
            self.build(log=lambda n: self.write("Base", self.base) if n == "Demo.Base" else None)
        self.assertEqual(initial, marker.read_bytes())
        self.assertTrue(from_cache.active(self.root, self.dest))
        local = self.dest / "Demo/Base.olean"
        valid = local.read_bytes()
        local.write_bytes(b"bad")
        self.assertFalse(from_cache.active(self.root, self.dest))
        with self.assertRaisesRegex(ValueError, "Invalid private"):
            self.build()
        local.write_bytes(valid)
        h = json.loads(initial)["units"]["Demo.Base"]
        blob = self.store / h[:2] / h / "blob.olean"
        blob.write_bytes(b"bad")
        with self.assertRaisesRegex(ValueError, "Invalid compiled"):
            self.build(dest=self.root / "other")
        self.assertFalse((self.root / "other").exists())
        self.assertTrue(from_cache.active(self.root, self.dest))

    def test_build_owner_and_unsupported_configuration(self):
        import engine
        lock = engine.addresses()[1]
        try:
            with lock.open("xb"):
                with self.assertRaisesRegex(ValueError, "active build"):
                    graph.command(self.root, ["Demo.Base"], 1, 1)
        finally:
            lock.unlink(missing_ok=True)
        with patch.object(graph, "compile_project", side_effect=ValueError("deliberate")):
            with self.assertRaisesRegex(ValueError, "deliberate"):
                graph.command(self.root, ["Demo.Base"], 1, 1)
        self.assertFalse(lock.exists())
        self.config.write_text('name="demo"\n[[lean_lib]]\nname="Demo"\nmoreLeanArgs=["-j4"]\n')
        with self.assertRaisesRegex(ValueError, "custom"):
            graph.options(self.root)

    def test_exported_core_definitions_and_independent_claims(self):
        import audit
        import contextlib
        import io
        self.write("Rules", "module\npublic def Eligible (n : Nat) : Prop := n = n\n"
                   "public theorem eligibleAll (n : Nat) : Eligible n := Eq.refl n\n")
        self.write("Data", "theorem zeroOK : 0 = 0 := rfl\n")
        rows = [dict(id="main", module="Demo.Rules", declaration="eligibleAll", type="∀ n, Eligible n"),
                dict(id="other", module="Demo.Data", declaration="zeroOK", type="0 = 0")]
        good = {"Eligible": "fun n : Nat => n = n"}
        wrong = {"Eligible": "fun n : Nat => n = 0"}
        with (patch.object(graph, "BASE", self.store),
              patch.object(graph, "library", return_value=self.root/"compiled/project"),
              contextlib.redirect_stdout(io.StringIO())):
            def run(items, defs):
                return audit.audit_cached(items, self.root, 2, definitions=defs)
            self.assertEqual(run(rows, good), 0)
            with patch.object(audit, "once", side_effect=AssertionError("unnecessary recompile")):
                self.assertEqual(run(rows, good), 0)
            self.assertEqual(run(rows, wrong), 1)
            self.assertEqual(run(rows[:1], good), 0)
            self.assertEqual(run(rows[:1], wrong), 1)
            self.write("Rules", "module\npublic def Eligible (n : Nat) : Prop := n ≤ n\n"
                       "public theorem eligibleAll (n : Nat) : Eligible n := Nat.le_refl n\n")
            self.assertEqual(run(rows, None), 0)
            self.assertEqual(run(rows, good), 1)

    def test_official_library_and_cached_claim_map(self):
        import audit
        import contextlib
        import io
        fast = self.root / "compiled/project"
        self.build(dest=fast, threads=4)
        rows = [dict(id="pair", module="Demo.Both", declaration="bothSides", type="1 = 1")]
        with (patch.object(graph, "BASE", self.store), patch.object(graph, "library", return_value=fast),
              contextlib.redirect_stdout(io.StringIO()) as output):
            r = graph.command(self.root, self.targets, 2, 4, official=True)
            self.assertEqual(r["scope"], "official_modules")
            self.assertEqual(Path(r["library"]), self.root / "official/project")
            self.assertFalse(r["differing"])
            self.assertGreater(r["compared"], 6)
            self.assertEqual(audit.audit_cached(rows, self.root, 2), 0)
            self.assertIn("PASS", output.getvalue())
            with patch.object(audit, "once", side_effect=AssertionError("Repeated official import")):
                self.assertEqual(audit.audit_cached(rows, self.root, 2), 0)
            self.assertIn("Reused 1 official import checks", output.getvalue())
            self.assertEqual(audit.audit_cached([dict(rows[0], type="1 = 2")], self.root, 2), 1)
            self.assertEqual(output.getvalue().count("PASS"), 2)
            self.assertTrue(from_cache.active(self.root, fast))
            self.write("Both", "module\npublic import Demo.Left\npublic import Demo.Right\n"
                       "public theorem bothSides : 1 = 2 → False := by decide\n")
            self.assertEqual(audit.audit_cached(rows, self.root, 2), 1)

    def test_axiom_audit_checks_each_copy_of_a_theorem(self):
        import audit
        # Model an external dependency. Its axioms count only when a local
        # proof uses them. The first imported copy uses neither axiom.
        self.write("Base", "module\npublic axiom extraA : True\npublic axiom extraB : True\n")
        self.write("Clean", "module\npublic theorem standing : True := trivial\n")
        self.write("Left", "module\npublic import Demo.Base\npublic theorem standing : True := extraA\n")
        self.write("Right", "module\npublic import Demo.Base\npublic theorem standing : True := extraB\n")
        self.write("Both", "module\npublic import Demo.Clean\npublic import Demo.Left\npublic import Demo.Right\n")
        self.targets = ["Demo.Both"]
        self.build()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [self.dirs[0], self.dest])))
        checked = ["Demo.Clean", "Demo.Left", "Demo.Right", "Demo.Both"]
        result = audit.project_axioms(self.lean, env, self.targets, checked)
        self.assertFalse(result["ok"])
        self.assertEqual(result["declarations"], 3)
        self.assertEqual(result["violations"], {"standing": ["extraA", "extraB"]})

    def test_full_upstream_axiom_coverage_including_private_and_legacy(self):
        import audit
        import contextlib
        import io
        fast = self.root / "compiled/project"
        with (patch.object(graph, "BASE", self.store), patch.object(graph, "library", return_value=fast),
              contextlib.redirect_stdout(io.StringIO()) as output):
            self.assertEqual(audit.audit_cached([], self.root, 2, targets=self.targets), 0)
            report = json.loads(output.getvalue().splitlines()[-1])
            self.assertEqual(report["modules"], 6)
            self.assertGreaterEqual(report["declarations"], 6)
            self.write("Base", self.base + "private axiom untrusted : False\n"
                       "private theorem fromIt : False := untrusted\n")
            self.assertEqual(audit.audit_cached([], self.root, 2, targets=self.targets), 1)
            report = json.loads(output.getvalue().splitlines()[-1])
            self.assertFalse(report["ok"])
            self.assertTrue(any(n.endswith("fromIt") for n in report["violations"]))
        with patch.object(audit, "once", return_value=("FLOW [\"Demo.Base\",[]]\n", False)):
            with self.assertRaisesRegex(ValueError, "Incomplete"):
                audit.project_axioms(self.lean, {}, ["Demo.Left"], ["Demo.Base", "Demo.Left"])

    def test_live_build_tracks_changed_interfaces_and_unrelated_readers(self):
        from broker import Pool
        def locate(p, dirs, *, compiled=False):
            return self.root / ("compiled" if compiled else "old") / "test"
        # Exercise the live dependency graph with stock Lean on every OS.
        # The private driver selector itself requires a Windows toolchain.
        with (patch.object(graph, "BASE", self.store), patch.object(graph, "library", locate),
              patch.object(from_cache, "library", locate),
              patch.object(graph, "private_driver", return_value=self.lean) as driver):
            service = Pool(cache=self.root, portable=True, workers=3)
            try:
                def command(**opts):
                    return service.request(**dict(dict(op="compile", modules=self.targets, jobs=2,
                                                       cache=str(self.root), threads=2, official=False), **opts))
                def check():
                    return service.request(op="check", modules=["Demo.Both"], axioms=["bothSides"])
                self.assertFalse(command(cache=str(self.root / "other"))["ok"])
                initial = command()
                self.assertTrue(initial["ok"], initial)
                driver.assert_called_once()
                self.assertTrue(check()["ok"])
                self.assertEqual(check()["mode"], "hit")
                official = command(official=True)
                self.assertTrue(official["ok"], official)
                self.assertEqual(official["build"]["workers_kept"], 1)
                self.assertEqual(check()["mode"], "hit")
                self.assertTrue(service.request(op="check", modules=["Demo.Base"])["ok"])
                self.write("Base", self.alt)
                changed = command()
                self.assertEqual(changed["build"]["compiled"], 3)
                self.assertEqual(changed["build"]["workers_kept"], 1)
                self.assertEqual(changed["build"]["workers_closed"], 1)
                self.assertTrue(check()["ok"])
                self.write("Base", self.alt + "public theorem wrong : False := by sorry\n")
                self.assertFalse(command()["ok"])
                self.assertFalse(check()["ok"])
                self.write("Base", self.base + "public theorem another : True := trivial\n")
                changed = command()
                self.assertTrue(changed["ok"], changed)
                self.assertEqual(changed["build"]["compiled"], 6)
                self.assertGreater(changed["build"]["workers_closed"], 0)
                self.assertNotEqual(check()["mode"], "hit")
                self.write("More", "module\npublic import Demo.Both\npublic theorem more : 1 = 1 := bothSides\n")
                grown = command(modules=[*self.targets, "Demo.More"])
                self.assertTrue(grown["ok"], grown)
                self.assertEqual(grown["build"]["compiled"], 1)
                self.assertEqual(grown["build"]["workers_closed"], 0)
                self.assertEqual(check()["mode"], "hit")
            finally:
                service.close()
