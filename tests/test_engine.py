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
from broker import Job, Pool, Worker, common
from engine import call, addresses
import native
import images
import from_cache
import tactics
from unittest.mock import patch
from batch import Batch
from premises import Catalog

CLI = ROOT / "scripts" / "lean_batch.py"
GOOD = "import Demo.Library\nexample : useMe 1 = 2 := rfl\n"
BAD = GOOD.replace("= 2", "= 4")
BASE = "def useMe (a : Nat) := a + 1\n"


class NameLookup(unittest.TestCase):
    def test_namespace_missing_word_and_typo(self):
        names = ["Set.mem_insert_iff", "Finset.mem_insert", "Set.mem_diff", "Set.mem_union",
                 "Nat.add_comm", "Nat.add_assoc", "MyGroup.mul_le_mul_right", "pow_lt_pow₀"]
        db = Catalog(names * 2)
        self.assertEqual(len(db.items), len(names))
        for q, target in [("mem_insert_iff", names[0]), ("Set.mem_iff", names[0]),
                          ("Nat.add_com", names[4]), ("Nat.add_comm", names[4]),
                          ("Nat.add_assco", names[5]), ("mul_le_mul_right.mp", names[6]),
                          ("pow_lt_pow", names[7])]:
            self.assertIn(target, db.lookup(q), q)
        self.assertEqual(db.lookup("Set.mem_insert_iff.mpr"), [names[0]])
        self.assertEqual(db.lookup("Set.mem_insert_iff.1"), [names[0]])
        self.assertEqual(Catalog(["Iff", "Iff.mp"]).lookup("Iff.mp"), ["Iff.mp"])
        self.assertEqual(db.lookup("NoSuchLemma"), [])
        self.assertLessEqual(len(db.lookup("Set.mem_insert_iff", 1)), 1)

    def test_library_renames_word_boundaries_and_opened_namespaces(self):
        names = ["tendsto_finsetSum", "MeasureTheory.integral_finsetSum",
                 "Finset.integral", "List.tendsto_sum", "Foo.sum_prod"]
        db = Catalog(names)
        self.assertEqual(db.lookup("tendsto_finset_sum")[0], names[0])
        self.assertEqual(db.lookup("integral_finset_sum")[0], names[1])
        self.assertEqual(db.lookup("Foo.sumProd")[0], names[-1])

    def test_diagnostics_are_bounded_and_deduplicated(self):
        output = "Unknown identifier `h`\nUnknown constant `Nat.mul_com`\n" * 2
        output += "\n".join(f"Unknown identifier `miss{i}₀`" for i in range(10))
        self.assertEqual(Catalog.missing(output), ["Nat.mul_com", *(f"miss{i}₀" for i in range(5))])
        self.assertEqual(Catalog.missing("type mismatch"), [])

    def test_import_impact_is_optional_and_uses_the_current_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            (src / "A.lean").write_text("import Mathlib\n")
            (src / "B.lean").write_text("import A\n")
            batch = Batch(src, src / "lib", ["B"])
            worker = Worker([], 2, 1, lambda *_: None, {})
            self.addCleanup(worker.close)
            plain, hints = [Job(dict(op="check", axioms=[], suggest=value), batch=batch,
                                source="", mapping={}) for value in (False, True)]
            worker.answer([plain, hints], dict(ok=True, output="", millis=0), "hit")
            self.assertNotIn("import_impact", plain.future.result())
            impact = hints.future.result()["import_impact"]
            self.assertEqual(impact["mathlib_entries"], ["A"])
            self.assertEqual(impact["mathlib_consumers"], 2)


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

    def test_claim_preflight_rejects_an_extra_premise_and_untrusted_axiom(self):
        body = """import Demo.Library
structure Certificate where
  correct : ∀ n : Nat, useMe n = n + 1
theorem conditionalResult (h : Certificate) : ∀ n : Nat, useMe n = n + 1 := h.correct
theorem fullResult : ∀ n : Nat, useMe n = n + 1 := fun _ => rfl
axiom untrusted : ∀ n : Nat, useMe n = n + 1
"""
        source = Path("Demo/Main.lean")
        source.write_text(body, encoding="utf-8")
        p = self.pool()
        def claim(key, decl):
            return dict(id=key, module="Demo.Main", declaration=decl,
                        type="∀ n : Nat, useMe n = n + 1", depends=[])
        def check(*rows):
            return p.request(op="claims", modules=["Demo.Main"], claims=list(rows))
        full = claim("Full result", "fullResult")
        weaker = claim("Extra condition", "conditionalResult")
        self.assertTrue(p.request(op="check", modules=["Demo.Main"],
                                  axioms=["conditionalResult"])["ok"])
        r = check(full, weaker)
        self.assertFalse(r["ok"], r)
        self.assertIn("Extra condition:1:", r["output"])
        self.assertIn("Certificate", r["output"])
        r = check(full)
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["scope"], "claim_preflight")
        self.assertGreater(r["reused_prefix_chars"], 0)
        r = check(claim("Unproved", "untrusted"))
        self.assertFalse(r["ok"], r)
        self.assertIn("untrusted", r["output"])
        self.assertEqual(source.read_text("utf-8"), body)

    def test_quantified_inputs_are_scoped_and_nested_fields_are_classified(self):
        text = """def Valid : Prop := True
def Contact (j : Nat) : Prop := j = j
structure Submission : Type where
  size : Nat
  ready : ∀ j : Nat, Contact j
structure Market where
  total : Nat
structure Offer where
  sub : Submission
  bound : 1 ≤ 2
theorem direct (h : Valid) : Valid := h
theorem forAllPremise (h : ∀ j, Contact j) : Contact 1 := h 1
theorem joint (h : Valid ∧ Contact 1) : Valid := h.left
theorem accept (s : Submission) : Contact 1 := s.ready 1
theorem readMarket (m : Market) : m.total = m.total := rfl
theorem neg (h : ¬ Valid) : ¬ Valid := h
theorem choice (h : Valid ∨ Contact 1) : Valid ∨ Contact 1 := h
theorem conditional (h : Valid → Contact 0) : Contact 0 := h trivial
theorem finalOnly : Contact 1 := rfl
theorem nested (o : Offer) : Contact 1 := o.sub.ready 1
abbrev Alias := Submission
abbrev Raw := Market
structure Requirements : Prop where
  proof : ∀ j, Contact j
theorem aliasArg (s : Alias) : Contact 1 := s.ready 1
theorem aliasData (m : Raw) : m.total = m.total := rfl
theorem family (s : Nat → Submission) : Contact 1 := (s 0).ready 1
theorem logical (r : Requirements) : Contact 1 := r.proof 1
theorem absurdArg (h : False) : False := h
abbrev CertAlias := Requirements
theorem logicalAlias (r : CertAlias) : Contact 1 := r.proof 1
theorem vacuous (h : ∀ _ : Empty, Contact 0) : ∀ _ : Empty, Contact 0 := h
theorem noExtra : ∀ j, Contact j := fun _ => rfl
"""
        Path("Demo/Main.lean").write_text(text, encoding="utf8")
        service = self.pool()
        names = [s.split()[1] for s in text.splitlines() if s.startswith("theorem ")]
        result = service.request(op="check", modules=["Demo.Main"], inputs=names)
        self.assertTrue(result["ok"], result)
        uses = {(g["name"], r["declaration"], r["path"]): r
                for g in result["inputs"] for r in g["uses"]}
        self.assertEqual({decl for n, decl, _ in uses if n == "Valid"}, {"direct", "joint"})
        self.assertEqual({decl for n, decl, _ in uses if n == "Contact"},
                         {"forAllPremise", "joint", "accept", "nested", "aliasArg", "family",
                          "logical", "logicalAlias", "vacuous"})
        self.assertIn("∀", uses["Contact", "forAllPremise", "h"]["type"])
        self.assertIn("Empty", uses["Contact", "vacuous", "h"]["type"])
        self.assertIn("Contact", uses["Contact", "nested", "o.sub.ready"]["type"])
        self.assertIn(("Contact", "joint", "h.right"), uses)
        self.assertIn(("Contact", "family", "s.ready"), uses)
        self.assertIn(("Contact", "logicalAlias", "r.proof"), uses)
        self.assertEqual(uses["Submission", "aliasArg", "s"]["role"], "certificate")
        self.assertIn("Alias", uses["Submission", "aliasArg", "s"]["type"])
        self.assertEqual(uses["Market", "aliasData", "m"]["role"], "data")
        self.assertEqual(uses["Market", "readMarket", "m"]["role"], "data")
        self.assertEqual(uses["absurdArg.h", "absurdArg", "h"]["type"], "False")
        self.assertFalse(any(decl in {"noExtra", "finalOnly"} for _, decl, _ in uses))

    def test_requirements_isolate_extra_arguments_without_charging_alternate_proofs(self):
        import audit
        Path("Demo/Main.lean").write_text("""def Valid (n : Nat) : Prop := n = n
structure Cert : Type where
  proof : ∀ n, Valid n
theorem viaCert (c : Cert) : ∀ n, Valid n := c.proof
theorem independent : ∀ n, Valid n := fun _ => rfl
theorem weak : True := trivial
""", encoding="utf8")
        service = self.pool()
        rows = [dict(id=k, module="Demo.Main", declaration=k, type="∀ n, Valid n", depends=deps)
                for k, deps in [("viaCert", []), ("independent", ["viaCert"]), ("weak", ["independent"])]]
        def send(msg):
            return service.request(**msg)
        data = audit.requirements(rows, {"Valid": "fun n : Nat => n = n"}, send=send)
        self.assertFalse(data["ok"])
        self.assertEqual((data["matched"], data["total"]), (1, 3))
        self.assertTrue(data["definitions"]["Valid"]["matched"])
        first, second, third = data["claims"]
        self.assertEqual(first["planned_users"], ["independent", "weak"])
        self.assertEqual(first["unmatched_planned_users"], ["weak"])
        self.assertIn("c.proof", {x["path"] for x in first["inputs"]})
        self.assertTrue(second["matched"])
        self.assertFalse(third["matched"])
        good = [dict(rows[1], depends=[])]
        changed = audit.requirements(good, {"Valid": "fun n : Nat => n = 0"}, send=send)
        self.assertFalse(changed["ok"])
        self.assertEqual(changed["matched"], 1)
        self.assertFalse(changed["definitions"]["Valid"]["matched"])
        self.assertTrue(audit.requirements(good, {"Valid": "fun n : Nat => n = n"}, send=send)["ok"])

    def test_requirements_reject_mixed_revisions(self):
        import audit
        rows = [dict(id="x", module="Demo.Main", declaration="x", type="True", depends=[])]
        replies = iter([dict(ok=True, scope="claim_preflight", source_id="before"),
                        dict(ok=True, source_id="after", inputs=[])])
        with self.assertRaisesRegex(ValueError, "project changed"):
            audit.requirements(rows, send=lambda _: next(replies))

    def test_check_reports_shared_project_inputs_on_the_same_snapshot(self):
        body = """import Demo.Library
structure Contract where
  val : Nat
def Feasible (x : Contract) : Prop := x.val < 10
theorem firstResult {x : Contract} (h : Feasible x) : x.val < 10 := h
theorem secondResult (x y : Contract) (a : Feasible x) (b : Feasible y) :
    x.val < 10 ∧ y.val < 10 := ⟨a, b⟩
theorem plain : True := trivial
"""
        source = Path("Demo/Main.lean")
        source.write_text(body, encoding="utf-8")
        p = self.pool()
        def check(**kw):
            return p.request(op="check", modules=["Demo.Main"], **kw)
        original = check()
        self.assertTrue(original["ok"], original)
        self.assertNotIn("inputs", original)
        r = check(inputs=["firstResult", "secondResult", "firstResult"])
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["mode"], "hit")
        self.assertEqual([(g["name"], g["kind"], g["count"]) for g in r["inputs"]],
                         [("Contract", "structure", 2), ("Feasible", "proposition", 2)])
        self.assertEqual([u["implicit"] for u in r["inputs"][0]["uses"]], [True, False, False])
        self.assertEqual([u["binder"] for u in r["inputs"][1]["uses"]], ["h", "a", "b"])
        self.assertEqual(check(inputs=["plain"])["inputs"], [])
        self.assertFalse(check(inputs=["Nat.add_comm"])["ok"])
        self.assertFalse(check(inputs=["missing"])["ok"])
        self.assertFalse(check(inputs=[])["ok"])
        self.assertEqual(source.read_text("utf-8"), body)

    def test_find_resolves_real_signatures_without_consuming_a_proof_slot(self):
        p = self.pool()
        r = p.request(op="find", imports=["Init"], queries=["Nat.add_comm", "Nat.add_comm"])
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["scope"], "imported_declarations")
        self.assertIn("startup_s", r)
        hit, = r["results"]
        self.assertTrue(hit["exact"])
        row, = hit["matches"]
        self.assertEqual(row["name"], "Nat.add_comm")
        self.assertTrue(row["module"].startswith("Init."))
        self.assertIn("=", row["type"])
        deprecated = p.request(op="find", imports=["Init"], queries=["if_pos"])
        hit = deprecated["results"][0]["matches"][0]
        self.assertTrue(hit["deprecated"])
        self.assertEqual(hit["replacement"]["name"], "ite_eq_left")
        self.assertIn("Decidable", hit["replacement"]["type"])
        projected = p.request(op="find", imports=["Init"],
                              queries=["and_comm.1", "and_comm.mpr", "Iff.mp", "Nat.add_comm"] * 8)
        self.assertTrue(projected["ok"], projected)
        left, right, actual, _ = projected["results"]
        for suggestion in (left, right):
            self.assertFalse(suggestion["exact"])
            self.assertEqual(suggestion["matches"][0]["name"], "and_comm")
        self.assertTrue(actual["exact"])
        self.assertEqual(actual["matches"][0]["name"], "Iff.mp")
        w, = p.pool.values()
        self.assertIsNone(w.catalog)
        self.assertFalse(w.bank)
        before = p.request(op="check", modules=["T"], text="import Init\n#check Wrong.add_comm\n")
        self.assertFalse(before["ok"])
        self.assertNotIn("startup_s", before)
        got = p.request(op="find", imports=["Init"], queries=["Wrong.Nat.add_comm", "nonexistent₀"])
        self.assertTrue(got["ok"], got)
        near, empty = got["results"]
        self.assertFalse(near["exact"])
        self.assertIn(row, near["matches"])
        self.assertFalse(empty["matches"])
        self.assertEqual(len(w.bank), 1)
        hinted = p.request(op="check", modules=["T"], text="import Init\n#check Wrong.add_comm\n",
                           suggest=True)
        self.assertFalse(hinted["ok"])
        self.assertEqual(hinted["output"], before["output"])
        self.assertEqual(hinted["suggestions"][0]["query"], "Wrong.add_comm")
        self.assertIn(row, hinted["suggestions"][0]["matches"])
        after = p.request(op="check", modules=["T"], text="import Init\n#check Wrong.add_comm\n")
        self.assertNotIn("suggestions", after)
        self.assertEqual(after["mode"], "hit")
        self.assertFalse(after["ok"])
        self.assertEqual(after["output"], before["output"])
        self.assertEqual(p.stats()["starts"], 1)
        old = p.request(op="check", modules=["T"], suggest=True,
                        text="import Init\nexample : (if True then 1 else 0) = (1:Nat) := if_pos trivial\n")
        self.assertFalse(old["ok"])
        self.assertEqual(old["suggestions"][0]["matches"], [hit])

    def test_find_rejects_source_injection_and_uncompiled_imports(self):
        p = self.pool()
        for kwargs in (dict(queries=["A\n#eval 1"]), dict(queries=["x"], imports=["Init\n#eval 1"]),
                       dict(queries=["x"], limit=True), dict(queries=["x"], limit=6),
                       dict(queries=["x"], imports=["Demo.Library"]), dict(queries=["x"] * 33),
                       dict(queries=[".1"]), dict(queries=["bad name.2"]),
                       dict(queries=[]), dict(queries=["x"], text="import Lean")):
            r = p.request(op="find", **kwargs)
            self.assertEqual(r["mode"], "input-error", r)
        self.assertFalse(p.pool)

    def test_an_open_before_noncomputable_section_stays_in_its_own_file(self):
        p = self.pool()
        self.lib.write_text("namespace Lib\ndef cookie := 1\nend Lib\n"
                            "open Lib\nnoncomputable section\nexample : cookie = 1 := rfl\n")
        code = "import Demo.Library\nexample : cookie = 1 := rfl\n"
        bad = p.request(op="check", modules=["Demo.Main"], text=code)
        self.assertFalse(bad["ok"], bad)
        self.assertIn(str(Path("Demo/Main.lean"))+":2:", bad["output"])
        good = p.request(op="check", modules=["Demo.Main"],
                         text=code.replace("cookie", "Lib.cookie"))
        self.assertTrue(good["ok"], good)

    def test_import_analysis_reuses_checked_source_without_an_extra_section(self):
        p = self.pool()
        code = Batch(Path("."), Path(".lake/build/lib/lean"), ["Demo.Main"]).render([])[0]
        first = p.request(op="check", modules=["Demo.Main"])
        self.assertTrue(first["ok"], first)
        r = p.request(op="inspect_imports", modules=["Demo.Library"], text=code+"\n#check useMe\n")
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["reused_prefix_chars"], len(code))
        self.assertEqual(p.stats()["starts"], 1)
        for args in (dict(text=GOOD), dict(text=code, axioms=["useMe"]), {}):
            rejected = p.request(op="inspect_imports", modules=["Demo.Main"], **args)
            self.assertEqual(rejected["mode"], "input-error")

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
        profiled = p.request(**q, profile_from=2)
        self.assertTrue(profiled["ok"], profiled)
        self.assertEqual(profiled["scope"], "profile_prefix")
        self.assertEqual(profiled["profile"]["budget"], 5000)
        bad = p.request(**{**q, "text": src.replace("rfl", "exact True.intro")},
                        profile_from=2, budget=15000)
        self.assertFalse(bad["ok"])
        self.assertIn("Main.lean:3:", bad["output"])
        for fields in [dict(profile_from=True), dict(profile_from=1), dict(profile_from=4),
                       dict(profile_from=2, budget=0), dict(profile_from=2, budget=True),
                       dict(budget=200), dict(op="check", profile_from=2)]:
            self.assertEqual(p.request(**{**q, **fields})["mode"], "input-error")
        ordinary = p.request(**q)
        self.assertTrue(ordinary["ok"])
        self.assertNotIn("profile", ordinary)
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
            profile = cmd("focus", "Demo.Main", "--profile-from", "2", "--through", "2", "--budget", "7000")
            self.assertEqual((profile["scope"], profile["profile"]["budget"]), ("profile_prefix", 7000))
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
