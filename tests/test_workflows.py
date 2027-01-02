"""End-to-end checks of the new agent workflows on the portable Lean worker."""
from __future__ import annotations

import os
import json
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ROOT / "scripts"
sys.path.insert(0, str(TOOLS))
from batch import Batch, header, stamp
from broker import Pool
from solve import apply_checked, digest, rewrite, repair_sites
import brief
import premises
import revise
import draft
import transfer
import iterate
import sweep


class Project(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory(prefix="flow proofs ")
        self.addCleanup(folder.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(folder.name)
        self.path = Path("Demo/Main.lean")
        self.path.parent.mkdir()
        Path("lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
        Path("lakefile.toml").write_text('name = "demo"\n[[lean_lib]]\nname = "Demo"\n')
        self.path.write_text("", "utf-8")


class Text(Project):
    def test_large_plan_rejects_truncated_later_batch(self):
        sizes = []

        def partial(request):
            batch = request["merge"]
            sizes.append(len(batch))
            return [dict(index=r["index"], choice=0) for r in batch if r["index"] < 257]

        with self.assertRaisesRegex(ValueError, "Incomplete merge"):
            iterate.check_proposals(partial, 1, 2, [dict(index=i) for i in range(258)])
        self.assertEqual(sizes, [256, 2])

    def test_diagnostic_edits_require_exact_tokens_and_messages(self):
        body = "by\n  intro α\n  simpa only [h] using\n    hf"
        a = body.encode().index(b"simpa")
        hint = ["simpaMismatch", a, len(body.encode()), ""]
        self.assertEqual(iterate.corrected(body, [hint]), body.replace(" using", " using!"))
        self.assertIsNone(iterate.corrected(body, [["simpaMismatch", a-2, len(body.encode()), ""]]))
        self.assertIsNone(iterate.corrected(body, [["sequence", a, a+3, ";"]]))
        self.assertIsNone(iterate.corrected(body, [["sequence", 9, 10, ";"]]))
        f = iterate.diagnostic_edit
        self.assertEqual(f("sequence", "<;>", ";"), ";")
        self.assertIsNone(f("sequence", "<;>", "; done"))
        self.assertIsNone(f("simpaMismatch", "simpa using! hf", ""))
        self.assertIsNone(f("simpaMismatch", "simpa [-- using x\n] using h", ""))
        self.assertEqual(f("linter.unnecessarySimpa", "simpa [h]", "simp [h]"), "simp [h]")
        self.assertIsNone(f("linter.unnecessarySimpa", "simpa [h]", "simp [k]"))
        dep = "\x60A.old\x60 has been deprecated: Use \x60A.new\x60 instead"
        self.assertEqual(f("deprecatedName", "old", dep), "new")
        self.assertIsNone(f("deprecatedName", "old", dep.replace("A.new", "Other.new")))
        self.assertIsNone(f("deprecatedName", "older", dep))
        self.assertIsNone(f("deprecatedName", "old", dep.replace("A.new", "A.new; done")))
        mismatch = ("Application type mismatch: The argument\n  hp\nhas type\n  x < y\n"
                    "but is expected to have type\n  y ∈ Set.Ioi x\nin the application\n  F hp")
        self.assertEqual(f("argumentMismatch", "hp", mismatch), "(Set.mem_Ioi.mpr hp)")
        self.assertIsNone(f("argumentMismatch", "hm", mismatch))
        self.assertIsNone(f("argumentMismatch", "hp", mismatch.replace("Ioi", "Ici")))
        self.assertIsNone(f("argumentMismatch", "hp", mismatch.replace("Set.Ioi", "Other.Ioi")))

    def test_repair_uses_lean_byte_spans_and_refuses_new_instructions(self):
        body = "by\n  intro α\n  simp [α, foo]"
        raw = body.encode()
        a = raw.index(b"simp")
        usable = ["linter.unusedSimpArgs", a, len(raw), "simp [α]"]
        self.assertEqual(iterate.corrected(body, [usable]), body[:body.index("simp")] + "simp [α]")
        for text in ("simp [other]", "simp [α]; done", "simp only [α]", "simp [α]\n  sorry"):
            self.assertIsNone(iterate.corrected(body, [[*usable[:3], text]]))
        for text in ("by rfl; ring", "by\n  · ring", "by\n  ring\n  done"):
            self.assertIsNone(iterate.corrected(text, [["closed", text.encode().index(b"ring"),
                                                        len(text.encode()), ""]]))

    def test_simultaneous_proof_replacements(self):
        self.assertEqual(revise.replace("x y x", {"x": "y", "y": "z"}), "y z y")
        self.assertIsNone(revise.replace("x", {"z": "b"}))
        with self.assertRaisesRegex(ValueError, "Overlapping"):
            revise.replace("xy", {"xy": "z", "y": "w"})

    def test_body_edits_have_one_immutable_coordinate_system(self):
        body = "by\n  intro α\n  have t := a\n  intro α\n  done"
        actual = revise.edit_lines(body, [[2, 1, "  intro h\n  intro p"], [3, 0, "  clear p"],
                                          [4, 2, None], [6, 0, "  exact t"]])
        self.assertEqual(actual, "by\n  intro h\n  intro p\n  clear p\n  have t := a\n  exact t")
        for invalid in ([[0, 2, None]], [[5, 2, None]], [[6, 0, None]], [[4, -1, ""]],
                        [[3, 1, None], [3, 1, ""]], [[2, 0, "p"], [2, 1, "k"]], [[1, 0, 2]],
                        [[1, 4, "a"], [4, 1, "b"]], [[2, 1]], [[True, 1, "b"]]):
            with self.assertRaises(ValueError):
                revise.edit_lines(body, invalid)

    def test_source_hints_are_earlier_linked_statements(self):
        Path("Demo/Basis.lean").write_text(
            'namespace Market\n/- outer /- nested -/\nlemma hidden : market := by sorry\n-/\n'
            'private theorem secret : market := by sorry\n'
            'lemma price_le (p : market) : p ≤ p := by sorry\nend Market\n', "utf-8")
        Path("Demo/Else.lean").write_text("theorem other : market := by sorry\n", "utf-8")
        self.path.write_text(
            'import Demo.Basis\nnamespace Sales\nsection\n'
            'private lemma price (p : market) : p ≤ p := by sorry\n'
            'theorem price_now (p : market) :\n  p ≤ p := by\n  sorry\n'
            'theorem price_later (p : market) : p ≤ p := by sorry\nend\nend Sales\n'
            'theorem outside : True := by trivial\n', 'utf-8')
        index = premises.Sources(Path.cwd())
        index.read("Demo.Else")
        self.assertEqual(index.locate("Demo.Main", 7).name, "Sales.price_now")
        self.assertEqual(index.locate("Demo.Main", 11).name, "outside")
        candidates = index.rank("Demo.Main", 7, "p : market\n⊢ p ≤ p")
        self.assertEqual({(v.name, v.line) for v in candidates}, {("Market.price_le", 6), ("Sales.price", 4)})
        goal = dict(goal="p : market\n⊢ p ≤ p", line=7, facts=[0, 1, 2, 3])
        typed = [dict(name="f"+str(i), signature="Nat") for i in range(4)]
        result = index.combine("Demo.Main", goal, typed, 4)
        self.assertEqual(result[:2], typed[:2])
        self.assertEqual({v["module"] for v in result[2:]}, {"Demo.Basis", "Demo.Main"})
        self.assertEqual(len(result), 4)
        self.assertEqual(index.combine("Demo.Main", goal, typed, 0), [])
        typed[3]["name"] = "Sales.price"
        result = index.combine("Demo.Main", goal, typed, 4)
        self.assertIn(typed[3], result)
        self.assertEqual(len({v["name"] for v in result}), 4)

    def test_nested_repairs_choose_one_location_per_error(self):
        outer = dict(line=3, column=3, width=30, selected=None)
        left = dict(line=3, column=5, width=9, selected="rfl")
        right = dict(line=3, column=22, width=6, selected=None)
        self.assertEqual(repair_sites([right, outer, left]), [left, right])
        complete = dict(outer, selected="simp")
        self.assertEqual(repair_sites([complete, left, right]), [complete])
        with self.assertRaisesRegex(ValueError, "nested"):
            repair_sites([outer, dict(right, width=40)])

    def test_diagnostics_show_earlier_related_source_only(self):
        Path("Demo/Basis.lean").write_text(
            "namespace Other\ntheorem price_le : True := trivial\nend Other\n"
            "namespace Market\ntheorem price_le : True := trivial\nend Market\n", "utf-8")
        self.path.write_text(
            'import Demo.Basis\nnamespace Market\n'
            'theorem previous : True := by\n  exact price_le\n'
            '  -- fake price_le\n  /- fake price_le -/\n'
            'theorem target : True := by sorry\n'
            'theorem after_target : True := by\n  exact price_le (not_yet_in_scope)\n', "utf-8")
        index = premises.Sources(Path.cwd())
        detail = dict(error="application type mismatch\nin the application\n  price_le h", body_line=2)
        hits = premises.evidence(index, "Demo.Main", 7, "by\n  exact price_le h", detail)
        self.assertEqual(hits, [dict(module="Demo.Basis", line=5, name="Market.price_le", signature=": True"),
                                dict(module="Demo.Main", line=4, example="exact price_le")])
        self.assertEqual(premises.evidence(index, "Demo.Main", 7, "rfl", dict(error="failed")), [])

    def test_proof_packet_reaches_through_a_diamond(self):
        edges = dict(C=["B"], D=["B"], E=["C", "D"], F=["E"])
        schedule = list(brief.order(dict(blocked_by=edges, ready=["A", "B"]), "ABCDEF"))
        self.assertEqual(schedule, [("B", 4), ("A", 0), ("C", 2), ("D", 2), ("E", 1), ("F", 0)])
        with self.assertRaisesRegex(ValueError, "Cyclic"):
            list(brief.order(dict(blocked_by=dict(A=["B"], B=["A"])), "AB"))

    def test_live_stream_complete_entries_and_consistent_context(self):
        folder = Path("work")
        src = "theorem t : False := by sorry\n"
        self.path.write_text(src, "utf-8")
        entry = dict(module="Demo.Main", source_sha256=digest(src), positions=2,
                     complete=False, skipped=0, errors=0)
        facts = [dict(name="Demo.f", signature="ℕ → Prop")]
        goals = [dict(line=i, column=4, goal=f"n : ℕ\n⊢ n = {i}", facts=[0]) for i in (1, 2)]
        sweep.write(folder / "Demo/Main.goals.json", dict(entry, pending=goals, facts=facts, rejected=[]))
        event = dict(entry=entry, waiting_on=[], seconds=0.2)
        (folder / "stream.jsonl").write_bytes(json.dumps(event).encode() + b'\n{"entry":"\xe2')
        packet = brief.packet(folder)
        self.assertTrue(packet["partial"])
        self.assertEqual((packet["open_positions"], packet["processed"]), (2, 1))
        self.assertEqual(packet["facts"], facts)
        self.assertEqual(packet["modules"][0]["shared_context"], "n : ℕ\n")
        self.assertEqual(packet["modules"][0]["goals"][1]["goal"], "⊢ n = 2")
        self.assertEqual(brief.packet(folder, limit=1)["next_offset"], 1)
        self.assertEqual(brief.packet(folder, offset=1, facts=0)["facts"], [])
        self.path.write_text("changed\n", "utf-8")
        with self.assertRaisesRegex(ValueError, "changed"):
            brief.packet(folder)

    def test_masked_unicode_and_line_endings(self):
        original = "theorem π : True := by\r\n  sorry\r\ntheorem β : True := by sorry\n"
        edits = [
            dict(line=1, column=21, original="by\n  sorry", tactic="by\n  trivial"),
            dict(line=3, column=24, original="sorry", tactic="trivial")]
        expected = original.replace("sorry", "trivial")
        self.assertEqual(rewrite(original, edits), expected)
        self.path.write_bytes(original.encode("utf-8-sig"))
        answer = dict(ok=True, mode="combine", remaining=0, scope="full_preflight",
                      path=str(self.path), source_sha256=digest(original.replace("\r\n", "\n")),
                      edits=edits)
        for bad in (dict(remaining=1), dict(ok=False), dict(scope="kernel_replay")):
            with self.assertRaises(ValueError):
                apply_checked({**answer, **bad})
        self.assertTrue(apply_checked(answer))
        self.assertEqual(self.path.read_bytes(), expected.encode("utf-8-sig"))
        with self.assertRaisesRegex(ValueError, "changed"):
            apply_checked(answer)
        self.assertEqual(self.path.read_bytes(), expected.encode("utf-8-sig"))
        self.assertEqual(list(self.path.parent.glob(".leansprint-*")), [])

    def test_exact_anchors(self):
        text = "π := true\nβ := false\n"
        spans = [(1, (6, 10)), (3, (17, 22))]
        updated = "π := x\ny\nβ := z\n"
        edits, offsets = iterate.edits(text, updated, spans, {1, 3})
        self.assertIsNone(iterate.edits(text, updated, spans, {1, 2}))
        self.assertEqual([e["body"] for e in edits], ["x\ny", "z"])
        self.assertEqual(offsets, {1: 0, 3: 1})
        for changed in ("τ := true\nβ := false\n", text.replace("β", "γ"), text + "extra"):
            self.assertIsNone(iterate.edits(text, changed, spans, {1, 2}))
        self.assertIsNone(iterate.edits(text, text.replace("true", "z"), spans, {2}))

    def test_import_order_and_visibility(self):
        text = ("module\npublic import X\nimport all X\npublic meta import T\n"
                "import T\nmeta import all Q\n")
        self.path.write_text(text, "utf-8")
        plan = Batch(Path("."), Path("out"), ["Demo.Main"])
        self.assertTrue(plan.render([])[0].startswith(text))
        for source in ("import all X", "module\npublic import all X", "meta import X"):
            with self.assertRaises(ValueError):
                header(source, "bad")

    def test_verified_interface_survives_a_newer_body(self):
        Path("out/Demo").mkdir(parents=True)
        verified = {}
        for module, body in (("Main", "import Demo.Middle"), ("Middle", "import Demo.Old"),
                             ("Old", "def x := 3")):
            f = Path("Demo") / (module + ".lean")
            f.write_text(body, "utf-8")
            verified[f] = stamp(f)
            o = Path("out") / f.with_suffix(".olean")
            o.touch()
            os.utime(o, (1_700_000_000 + len(body), 1_700_000_000 + len(body)))
        os.utime("out/Demo/Old.olean", (1_700_100_000, 1_700_100_000))
        def order():
            return Batch(Path("."), Path("out"), ["Demo.Main"], verified=verified).order
        self.assertEqual(order(), ["Demo.Main"])
        Path("Demo/Old.lean").write_text("def x := 42", "utf-8")
        self.assertEqual(order(), ["Demo.Old", "Demo.Middle", "Demo.Main"])

    def test_old_proofs_are_only_suggestions(self):
        folder = Path("Previous")
        folder.mkdir()
        old = folder / "Old.lean"
        old.write_text("theorem move (n : Nat) : n = n := by\n  rfl\n", "utf-8")
        text = "theorem move (n : Nat) : n = n := by sorry\n"
        pos = text.index("by")
        def choices():
            return transfer.propose(folder, self.path, text, [(2, (pos, pos+8))])
        self.assertEqual(list(choices()[2]), ["by\n  rfl"])
        old.write_text("lemma move (n : Nat) : n = n := Eq.refl n\n", "utf-8")
        self.assertEqual(list(choices()[2]), ["Eq.refl n"])
        with self.assertRaises(ValueError):
            transfer.propose(self.path, self.path, text, [(2, (pos, pos+8))])
        self.assertFalse(transfer.propose(folder, self.path, text.replace("sorry", "  rfl"),
                                          [(2, (pos, pos+8))]))

    def test_rename_unique_helpers_in_old_proofs(self):
        old = Path("Old.lean")
        first = "lemma helper₁ (a : Nat) : a = a := rfl\n"
        last = "lemma finalStep (b : Nat) : b = b := helper₁ b\n"
        old.write_text(first + last, "utf-8")
        text = first.replace("helper₁", "helper₂") + last.replace("helper₁ b", "by sorry")
        def bodies(s):
            i = s.encode().index(b"by sorry")
            return list(transfer.propose(old, self.path, s, [(1, (i, i+8))])[1])
        self.assertEqual(bodies(text)[:2], ["helper₁ b", "helper₂ b"])
        self.assertNotIn("helper₂ b", bodies(first.replace("helper₁", "extra") + text))
        self.assertIsNone(transfer.rename_in_body("helper₁ b -- helper₁", {"helper₁": "x"}))

    def test_group_cycle_and_no_writes_on_partial(self):
        rows = [dict(id="a", module="One", depends=[]), dict(id="b", module="Two", depends=["a"]),
                dict(id="c", module="One", depends=["b"])]
        with self.assertRaisesRegex(ValueError, "cycle"):
            draft.schedule(rows)
        paths = {"One": Path("One.lean"), "Two": Path("Two.lean")}
        with self.assertRaises(ValueError):
            draft.write_new({"One": {"ok": True}, "Two": {"ok": False}}, paths)
        self.assertFalse(any(p.exists() for p in paths.values()))

    def test_exclude_assignments_in_types_from_donors(self):
        src = ("theorem a : letI : Inhabited Nat := ⟨0⟩; True := trivial\n"
               "theorem b : Holder where\n  proof := trivial\n"
               "theorem c : True := trivial\n")
        self.assertEqual([h["name"] for h, *_ in transfer.declarations(src)], ["c"])


class Proofs(Project):
    def setUp(self):
        super().setUp()
        self.pool = Pool(direct=True, portable=True)
        self.addCleanup(self.pool.close)

    def submit(self, op, text, **opts):
        return self.pool.request(op=op, modules=["Demo.Main"], text=text, **opts)

    def test_lazy_splitter_and_exact_statement(self):
        src = ("def score (x : Option Nat) := match x with | none => 0 | some n => n\n"
               "theorem a : score none = 0 := by sorry\n")
        plan = {"2": "by simp [score]"}
        done = self.submit("solve", src, plan=plan, only=True)
        self.assertTrue(done["ok"], done)
        self.assertEqual(done["edits"][0]["tactic"], plan["2"])
        for extra in ("\ndef forged.splitter := 0", "\naxiom forged : False",
                      "\ntheorem forged : True := trivial"):
            bad = self.submit("solve", src, plan={"2": plan["2"] + extra}, only=True)
            self.assertFalse(bad["ok"], bad)

    def test_proof_context_after_local_syntax_and_multibyte_comments(self):
        src = ("namespace Local\nsection\nvariable {α : Type}\n"
               "local notation \"σ\" => Option α\n"
               "/-- A declaration after a Unicode comment. 宇宙 -/\n"
               "theorem bla (x : σ) : x = x := by sorry\n"
               "theorem follow (x : σ) : x = x := by sorry\n"
               "end\nend Local\n")
        first = self.submit("solve", src, only=True, plan={"6": "Local.follow x", "7": "bla x"})
        self.assertFalse(first["ok"])
        self.assertEqual(first["planned"], 1)
        self.assertEqual(first["rejected"][0]["line"], 6)
        done = self.submit("solve", src, split=True,
                           plan={"6": "by\n  have t : x = x := by sorry\n  exact t", "7": "bla x"})
        self.assertTrue(done["ok"], done.get("output"))
        self.assertEqual(done["planned"], 2)

    def test_registered_private_matcher_and_universe_parameter(self):
        src = ("private theorem U.id.{v} (α : Type v) (x : α) : x = x := by sorry\n"
               "private theorem viaMatch (x : Option Nat) : ∃ n : Nat, n = n := by sorry\n")
        donor = Path("prior.lean")
        matching = ("by\n  let f : Option Nat → Nat\n    | none => 0\n    | some n => n\n"
                    "  exact ⟨f x, rfl⟩")
        donor.write_text(src.replace("by sorry", "by rfl", 1).replace("by sorry", matching), "utf-8")
        done = self.submit("solve", src, donor=str(donor.resolve()), limit=1)
        self.assertTrue(done["ok"], done.get("rejected"))
        self.assertEqual(done["transferred"], 2)
        self.assertEqual([x.name for x in premises.statements("M", src)], ["U.id", "viaMatch"])
        for forged in ("by exact ⟨0, rfl⟩\nprivate def viaMatch.match_1_1 := 0",
                       "by exact ⟨0, rfl⟩\naxiom viaMatch.match_1_1 : False"):
            bad = self.submit("solve", src, only=True, plan={"1": "by rfl", "2": forged})
            self.assertFalse(bad["ok"])
            self.assertEqual(bad["planned"], 1)

    def test_complete_plan_checks_all_ranges_and_does_not_cache_them_as_isolated(self):
        src = ("namespace Demo\n" + "".join(
            f"theorem α{i} (n : Nat) : n = n := by sorry\n" for i in range(10)) + "end Demo\n")
        proofs = {str(i + 2): "by\n  have β : n = n := rfl\n  exact β" for i in range(10)}
        done = self.submit("solve", src, plan=proofs, only=True, axioms=["Demo.α9"])
        self.assertTrue(done["ok"], done.get("output"))
        self.assertEqual((done["jointly_checked"], done["full_mode"]), (10, "hit"))
        self.assertTrue(self.submit("check", rewrite(src, done["edits"]))["ok"])
        partial = self.submit("solve", src, plan=dict(list(proofs.items())[:-1]),
                              only=True, axioms=["Demo.α9"])
        self.assertFalse(partial["ok"])
        self.assertEqual((partial["remaining"], partial["reused_bodies"], partial["jointly_checked"]),
                         (1, 0, 0))

    def test_batch_refuses_extra_commands_in_a_clean_file(self):
        src = "".join(f"theorem good{i} : True := by sorry\n" for i in range(9))
        plan = {str(n+1): "by trivial" for n in range(9)}
        plan["4"] = "by trivial\naxiom fake : False"
        report = self.submit("solve", src, plan=plan, only=True)
        self.assertFalse(report["ok"])
        self.assertEqual((report["jointly_checked"], report["planned"], report["remaining"]), (0, 8, 1))
        self.assertEqual(report["rejected"][0]["line"], 4)

    def test_batch_preserves_individual_diagnostics_and_next_alternatives(self):
        src = "".join(f"theorem good{i} : True := by sorry\n" for i in range(11))
        plan = {str(n+1): "by trivial" for n in range(11)}
        plan["4"] = ["by rfl", "by trivial"]
        report = self.submit("solve", src, plan=plan, only=True)
        self.assertTrue(report["ok"], report.get("output"))
        self.assertEqual(report["jointly_checked"], 0)
        self.assertEqual(report["edits"][3]["candidate"]["choice"], 2)

    def test_large_outlines_keep_positions_across_batches(self):
        count = 259
        src = "".join(f"theorem α{i} (n : Nat) : n = n := by sorry\n" for i in range(count))
        plan = {str(i+1): "by\n  sorry" for i in range(count)}
        final = str(count)
        plan[final] = "by\n  have t : n = n := by sorry\n  exact t"
        result = self.submit("solve", src, plan=plan, split=True)
        self.assertTrue(result["ok"], result.get("output"))
        self.assertEqual((len(result["outlines"]), result["planned"], result["skipped"]), (count, count, 0))
        self.assertEqual(result["edits"][-1]["line"], count)
        self.assertIn("exact t", result["edits"][-1]["tactic"])
        self.assertNotIn("sorry", rewrite(src, result["edits"]))

    def test_diagnostic_repairs_preserve_the_statement(self):
        src = """def step (n : Nat) := n + 1
theorem exactNew (α : Nat) : α = α := rfl
@[deprecated exactNew (since := "2025-01-01")] theorem exactOld (α : Nat) : α = α := rfl
theorem fromName (n : Nat) : n = n := by sorry
theorem closeTrivial : 1 = 1 := by sorry
theorem viaStep (α k : Nat) (h : step α = k) : α + 1 = k := by sorry
"""
        plans = {"4": "by exact exactOld n", "5": "by simpa", "6": "by\n  simpa only using\n    h"}
        opts = dict(plan=plans, tactics=["fail"])
        strict = self.submit("solve", src, only=True, **opts)
        self.assertFalse(strict["ok"], strict)
        repaired = self.submit("solve", src, **opts)
        self.assertTrue(repaired["ok"], repaired)
        result = rewrite(src, repaired["edits"])
        self.assertIn("exact exactNew n", result)
        self.assertIn("by simp\n", result)
        self.assertIn("using!\n    h", result)
        self.assertTrue(self.submit("check", result)["ok"])
        for wrong in (src.replace("α + 1 = k", "α + 2 = k"), src.replace("1 = 1", "1 = 2")):
            bad = self.submit("solve", wrong, **opts)
            self.assertFalse(bad["ok"], bad)
            self.assertGreaterEqual(bad["remaining"], 1)
            with self.assertRaises(ValueError):
                apply_checked(bad)

    def test_editor_hints_rechecked_without_polluting_exact_mode(self):
        src = ("theorem one (α : Nat) : α = α := by sorry\n"
               "theorem two : True := by sorry\n"
               "theorem three : Nat → True := by sorry\n")
        plan = {"1": "by\n  rfl\n  trivial", "2": "by\n  letI : Nonempty Nat := ⟨0⟩\n  trivial",
                "3": "fun i => trivial"}
        options = dict(plan=plan, tactics=["fail"])
        fixed = self.submit("solve", src, **options)
        self.assertTrue(fixed["ok"], fixed)
        self.assertEqual(fixed["planned"], 3)
        # Lean core and Mathlib enable different style linters.
        self.assertEqual([e["line"] for e in fixed["edits"] if e["candidate"].get("corrected")
                          and e["line"] != 2], [1, 3])
        self.assertIn("fun _i", rewrite(src, fixed["edits"]))
        self.assertFalse(self.submit("solve", src, only=True, **options)["ok"])
        self.assertTrue(self.submit("check", rewrite(src, fixed["edits"]))["ok"])
        bad = self.submit("solve", src.replace("two : True", "two : False"), **options)
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["rejected"][0]["body"], plan["2"])

    def test_iterate_checks_the_actual_theorem(self):
        src = ("theorem first (x : Nat) : x = x := by rfl\n"
               "theorem last (x : Nat) : x = x := first x\n")
        self.assertTrue(self.submit("check", src)["ok"])
        new = src.replace("by rfl", "by\n  exact Eq.refl x")
        changed = self.submit("iterate", new)
        self.assertTrue(changed["ok"], changed)
        self.assertEqual(changed["scope"], "edited_proofs")
        replay = self.submit("iterate", new, axioms=["last"])
        self.assertTrue(replay["ok"], replay)
        self.assertEqual(replay["scope"], "kernel_dependencies")
        self.assertEqual(self.submit("iterate", new, replay=True)["scope"], "kernel_replay")
        self.assertIn("'last' depends on axioms: []", replay["output"])
        self.assertGreaterEqual(replay["replayed"], 1)
        bad = self.submit("iterate", src.replace("by rfl", "True.intro"))
        self.assertFalse(bad["ok"], bad)
        self.assertNotEqual(self.submit("check", new)["mode"], "hit")
        changed_statement = self.submit("iterate", new.replace("x = x", "x = 7", 1))
        self.assertFalse(changed_statement["ok"], changed_statement)
        self.assertEqual(changed_statement["scope"], "full_preflight")

    def test_replay_follows_new_axiom_dependencies(self):
        src = ("axiom forbidden : True\ntheorem first : True := True.intro\n"
               "theorem last : True := first\n")
        self.assertTrue(self.submit("check", src, axioms=["last"])["ok"])
        changed = src.replace("True.intro", "forbidden")
        for op in ("iterate", "check"):
            result = self.submit(op, changed, axioms=["last"])
            self.assertFalse(result["ok"], result)
            self.assertIn("forbidden", result["output"])

    def test_dependency_closure_and_full_suffix(self):
        src = ("theorem a : True := True.intro\n"
               "inductive Bit where\n  | low\n  | high\n"
               "theorem unrelated : 2 = 2 := rfl\n"
               "theorem middle : Bit.low = Bit.low ∧ True := ⟨rfl, a⟩\n"
               "theorem b : True := middle.2\n"
               "theorem more : True := a\n")
        self.assertTrue(self.submit("check", src)["ok"])
        edit = src.replace("True.intro", "by trivial")
        needed = self.submit("iterate", edit, axioms=["b"])
        self.assertTrue(needed["ok"], needed)
        self.assertEqual(needed["scope"], "kernel_dependencies")
        self.assertGreaterEqual(needed["replayed"], 5)
        self.assertLess(needed["replayed"], needed["suffix"])
        full = self.submit("iterate", edit, axioms=["b"], replay=True)
        self.assertTrue(full["ok"], full)
        # Lean generates an unsafe Bit.ctorIdx._impl for this inductive.
        # The full path must elaborate the file, not report a replay that
        # would have silently skipped that constant.
        self.assertEqual(full["scope"], "full_preflight", full)
        self.assertIn("'b' does not depend on any axioms", full["output"])
        self.assertIn("'b' depends on axioms: []", needed["output"])
        self.assertFalse(self.submit("iterate", edit, axioms=["missing"])["ok"])

    def test_solve_at_goals_and_retry_only_new_hints(self):
        src = ('def txt := "sorry"\n-- sorry\ntheorem a (x : Nat) : x = x := by sorry\n'
               'theorem b : True := sorry\n')
        first = self.submit("solve", src, only=True, hints=[dict(line=3, tactics=["rfl"])])
        self.assertFalse(first["ok"], first)
        self.assertEqual((first["sites"], first["remaining"]), (2, 1))
        final = self.submit("solve", src, only=True, hints=[
            dict(line=3, tactics=["rfl"]), dict(line=4, tactics=["trivial"])])
        self.assertTrue(final["ok"], final)
        self.assertEqual((final["attempts"], final["reused_sites"]), (1, 1))
        updated = rewrite(src, final["edits"])
        self.assertIn(":= (by trivial)", updated)
        self.assertIn('"sorry"', updated)
        self.assertEqual(self.submit("check", updated)["mode"], "hit")

    def test_local_retry_mixed_lines_and_kernel_replay(self):
        src = ("theorem a : 2 = 2 := rfl\n"
               "theorem b : True := True.intro\n"
               "theorem c : 2 = 2 := a\n")
        work = src.replace("rfl", "by\n  sorry").replace("True.intro", "by sorry")
        no_base = self.submit("solve", work, local=True)
        self.assertFalse(no_base["ok"])
        self.assertTrue(self.submit("check", src)["ok"])
        opts = dict(only=True, local=True, hints=[dict(line=2, tactics=["rfl"]),
                                                dict(line=3, tactics=["exact False.elim"])])
        bad = self.submit("solve", work, **opts)
        self.assertFalse(bad["ok"], bad)
        self.assertEqual((bad["scope"], bad["remaining"]), ("goal_trials", 1))
        self.assertEqual(bad["pending"][0]["line"], 3)
        opts["hints"][1]["tactics"] = ["trivial"]
        done = self.submit("solve", work, **opts)
        self.assertTrue(done["ok"], done)
        self.assertEqual((done["scope"], done["isolated"]), ("edited_proofs", 2))
        self.assertEqual((done["attempts"], done["reused_sites"]), (1, 1))
        checked = self.submit("solve", work, axioms=["c"], **opts)
        self.assertTrue(checked["ok"], checked)
        self.assertIn("'c' depends on axioms: []", checked["output"])
        self.assertGreaterEqual(checked["replayed"], 1)
        self.assertFalse(self.submit("solve", work.replace("2 = 2", "2 = 3", 1), **opts)["ok"])
        self.assertNotEqual(self.submit("check", rewrite(work, checked["edits"]))["mode"], "hit")

    def test_local_plan_uses_exact_checked_source_and_never_saves(self):
        src = ("theorem a (x : Nat) : x = x := by\n  rfl\n"
               "theorem b (x : Nat) : x = x := a x\n"
               "theorem c (x : Nat) : x = x := b x\n")
        self.path.write_text(src, "utf-8")
        options = dict(plan={"2": ["by exact False.elim", "by\n  have h : x = x := by sorry\n  exact h"],
                             "3": "by exact False.elim"}, local=True, split=True, axioms=["c"])
        self.assertFalse(self.submit("solve", src, **options)["ok"])
        self.assertTrue(self.submit("check", src)["ok"])
        partial = self.submit("solve", src, **options)
        self.assertFalse(partial["ok"], partial)
        self.assertEqual((partial["remaining"], partial["planned"]), (1, 1))
        options["plan"]["3"] = "by exact a x"
        done = self.submit("solve", src, **options)
        self.assertTrue(done["ok"], done)
        self.assertEqual((done["planned"], done["reused_bodies"], done["leaf_trials"]), (2, 1, 0))
        self.assertEqual(done["scope"], "kernel_dependencies")
        with self.assertRaises(ValueError):
            apply_checked(done)
        for change in ({"write": True}, {"plan": {"3": "by exact c x"}},
                       {"plan": {"3": "by rfl\ntheorem unsafeExtra : True := trivial"}}):
            self.assertFalse(self.submit("solve", src, **{**options, **change})["ok"])
        self.assertFalse(self.submit("solve", src.replace("b x", "a x"), **options)["ok"])
        self.assertEqual(self.path.read_text("utf-8"), src)
        self.assertTrue(self.submit("check", rewrite(src, done["edits"]))["ok"])

    def test_plan_multiline_proofs_one_retry_and_no_partial_write(self):
        src = ("theorem a (p : Prop) : p → p := by\n  sorry\n"
               "theorem b (p : Prop) : p → p := by sorry\n"
               "theorem c : True := by sorry\n")
        plan = {"2": ["by exact False.elim", "by\n  intro h\n  exact h"], "3": "by rfl"}
        opts = dict(only=True, plan=plan, axioms=["b"], hints=[dict(line=4, tactics=["trivial"])])
        partial = self.submit("solve", src, **opts)
        self.assertFalse(partial["ok"], partial)
        self.assertEqual((partial["planned"], partial["remaining"], partial["recheck_ms"]), (1, 1, 0))
        self.assertEqual(partial["rejected"][0]["line"], 3)
        with self.assertRaises(ValueError):
            apply_checked(partial)
        plan["3"] = "a p"
        result = self.submit("solve", src, **opts)
        self.assertTrue(result["ok"], result)
        self.assertEqual((result["planned"], result["reused_bodies"], result["reused_sites"]), (2, 1, 1))
        self.assertEqual(result["attempts"], 1)
        self.assertTrue(self.submit("check", rewrite(src, result["edits"]), axioms=["b"])["ok"])
        for invalid in ({"1": "", "2": "by sorry"}, {"8": "trivial"}, {"2": []},
                        {"2": "fun h => h\ntheorem attack : True := trivial"}):
            self.assertFalse(self.submit("solve", src, only=True, plan=invalid)["ok"])

    def test_outlines_close_nested_goals_in_isolated_alternatives(self):
        src = ("theorem swap' (p q : Prop) (h : p) (k : q) : q ∧ p := by sorry\n"
               "theorem β (n : Nat) : n + 0 = n := by\n  sorry\n"
               "theorem γ : True := by sorry\n")
        plan = {"1": ["by\n  intro h\n  sorry", "by\n  constructor\n  · sorry\n  · sorry"],
                "3": "by\n  have e : n + 0 = n := by sorry\n  exact e",
                "4": "by\n  have h : False := by sorry\n  exact h.elim"}
        first = self.submit("solve", src, plan=plan, split=True, axioms=["swap'", "β", "γ"])
        self.assertEqual(first.get("planned"), 2, first)
        self.assertEqual([e["candidate"]["filled"] for e in first["edits"] if "candidate" in e], [2, 1])
        self.assertEqual(first["outlines"][-1]["pending"][0]["line"], 2)
        self.assertIn("False", first["outlines"][-1]["pending"][0]["goal"])
        plan["4"] = "by\n  have h : True := by sorry\n  exact h"
        done = self.submit("solve", src, plan=plan, split=True, axioms=["swap'", "β", "γ"])
        self.assertTrue(done["ok"], done)
        self.assertEqual((done["planned"], done["reused_bodies"]), (3, 2))
        self.assertEqual([o["reused"] for o in done["outlines"]], [True, True, True, False])
        text = rewrite(src, done["edits"])
        self.assertNotIn("sorry", text)
        self.assertTrue(self.submit("check", text)["ok"])

    def test_bad_outline_never_published(self):
        src = "theorem a : False := by sorry\n"
        bad = self.submit("solve", src, split=True, plan={"1": [
            "by\n  have h : False := by sorry\n  exact h",
            "by sorry\ntheorem unauthorized : True := trivial", "sorryAx False false"]})
        self.assertFalse(bad["ok"])
        self.assertFalse(bad.get("edits"), bad)
        with self.assertRaises(ValueError):
            apply_checked(bad)

    def test_repair_inside_an_unsaved_plan_and_keep_partial_steps(self):
        src = ("theorem a : True ∧ True := by sorry\n"
               "theorem b : True ∧ False := by sorry\n")
        plan = {"1": "by\n  constructor\n  · exact False.elim\n  · sorry",
                "2": "by\n  constructor\n  · sorry\n  · sorry"}
        result = self.submit("solve", src, plan=plan, split=True, fix=True)
        self.assertEqual(result.get("planned"), 1, result)
        self.assertEqual(result["edits"][0]["candidate"]["filled"], 2)
        self.assertEqual(result["outlines"][1]["draft"].count("sorry"), 1)
        partial = brief.previous_attempt(result["rejected"][0], result["outlines"])
        self.assertEqual(partial["open_steps"], 1)
        self.assertEqual(partial["subgoals"][0]["body_line"], 4)
        self.assertIn("False", partial["subgoals"][0]["goal"])
        self.assertFalse(result["ok"])
        again = self.submit("solve", src, plan=plan, split=True, fix=True)
        self.assertEqual((again["leaf_trials"], again["reused_bodies"]), (0, 2))
        with self.assertRaises(ValueError):
            apply_checked(again)

    def test_split_context_comes_only_from_prior_commands(self):
        src = ("namespace X\ndef tag (n : Nat) := n + 1\n"
               "theorem prior (n : Nat) : tag n = n+1 := rfl\n"
               "theorem missing : tag 1 = 3 := by sorry\n"
               "theorem another : tag 1 = 3 := by sorry\n"
               "theorem future (n : Nat) : tag n = n+1 := rfl\nend X\n")
        result = self.submit("solve", src, split=True)
        self.assertFalse(result["ok"], result)
        facts = result["facts"]
        first = {facts[i]["name"]: facts[i]["signature"] for i in result["pending"][0]["facts"]}
        self.assertIn("X.prior", first)
        self.assertIn("tag", first["X.prior"])
        self.assertIn(":=", first["X.tag"])
        self.assertNotIn("X.missing", first)
        self.assertNotIn("X.future", first)

    def test_draft_plan_keys_are_claim_ids(self):
        rows = [dict(id="a", module="M", declaration="one", type="True", depends=[]),
                dict(id="b", module="N", declaration="two", type="True", depends=["a"])]
        proofs = {"a": "True.intro", "b": ["by fail", "by\n  exact one"]}
        results, paths = draft.generate(rows, [], {}, proofs=proofs, send=lambda x: self.pool.request(**x))
        self.assertEqual(len(paths), 2, results)
        self.assertTrue(all(r["planned"] == 1 for r in results.values()), results)
        self.assertIn("exact one", results["N"]["source"])
        with self.assertRaises(ValueError):
            draft.generate(rows, [], {}, proofs={"other": "by omega"})
        self.assertEqual(self.path.read_text("utf-8"), "")

    def test_failed_tactic_and_unsound_trials(self):
        src = "theorem test : True := by exact False.elim\n"
        fixed = self.submit("solve", src, fix=True, only=True, tactics=["trivial"])
        self.assertTrue(fixed["ok"], fixed)
        self.assertEqual(fixed["edits"][0]["original"], "exact False.elim")
        impossible = "theorem bad : False := by sorry\naxiom futureFact : False\n"
        r = self.submit("solve", impossible, only=True, tactics=["exact bad", "exact futureFact", "sorry"])
        self.assertFalse(r["ok"], r)
        self.assertEqual(r["edits"], [])
        forced = "axiom forbidden : False\ntheorem bad : False := by sorry\n"
        r = self.submit("solve", forced, only=True, tactics=["exact forbidden"], axioms=["bad"])
        self.assertFalse(r["ok"], r)
        self.assertIn("forbidden", r["output"])

    def test_assemble_alternatives_without_editing_the_statements(self):
        src = ("private theorem α : True := by sorry\n"
               "theorem β (x : Nat) : x = x := by sorry\n")
        a = src.replace("by sorry", "by\n  trivial", 1)
        b = src.replace("by sorry", "by rfl")
        r = self.submit("combine", src, candidates=[b, a, a], axioms=["β"])
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["attempts"], 3)
        self.assertEqual([e["candidate"] for e in r["edits"]], [2, 1])
        self.assertTrue(self.submit("check", rewrite(src, r["edits"]), axioms=["β"])["ok"])
        for text in (a.replace("α", "τ"), a.replace("trivial", "trivial\naxiom malicious : False"),
                     src.replace("by sorry", "by admit")):
            rejected = self.submit("combine", src, candidates=[text])
            self.assertFalse(rejected["ok"], rejected)
            self.assertFalse(rejected.get("edits"), rejected)

    def test_reuse_old_source_in_a_new_namespace(self):
        old = Path("Old")
        old.mkdir()
        (old / "A.lean").write_text("namespace Old\ntheorem base : True := trivial\n"
                                    "theorem next : True := base\nend Old\n", "utf-8")
        src = ("namespace New\ntheorem base : True := by sorry\n"
               "theorem next : True := by sorry\nend New\n")
        r = self.submit("combine", src, donor=str(old), axioms=["New.next"])
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["sites"], 2)
        self.assertEqual(r["edits"][1]["candidate"]["line"], 3)
        weaker = src.replace("next : True", "next : False")
        bad = self.submit("combine", weaker, donor=str(old), axioms=["New.next"])
        self.assertFalse(bad["ok"], bad)
        self.assertEqual(bad["remaining"], 1)

    def test_speculative_budget_and_explicit_plans_are_distinct(self):
        source = Path("Many.lean")
        source.write_text("theorem raw (x y : Nat) : x + y = y + x := by omega\n"
                          "theorem keep (x y : Nat) : x + y = y + x := by omega\n", "utf-8")
        draft_text = ("theorem fresh (x y : Nat) : x + y = y + x := by sorry\n"
                      "theorem keep (x y : Nat) : x + y = y + x := by sorry\n")
        limited = self.submit("solve", draft_text, donor=str(source), budget=1)
        self.assertEqual(limited["transferred"], 1, limited)
        self.assertTrue(any(e.get("candidate", {}).get("exact") for e in limited["edits"]))
        lifted = self.submit("solve", draft_text, donor=str(source), budget=8000)
        self.assertTrue(lifted["ok"], lifted)
        self.assertEqual(lifted["transferred"], 2)
        self.assertEqual(lifted["reused_bodies"], 1)
        explicit = self.submit("solve", draft_text, donor=str(source), budget=1, plan={"1": "by omega"})
        self.assertTrue(explicit["ok"], explicit)
        self.assertEqual((explicit["planned"], explicit["transferred"]), (1, 1))
        self.assertNotIn("maxHeartbeats", rewrite(draft_text, explicit["edits"]))

    def test_unrelated_name_does_not_trigger_whole_proof_elaboration(self):
        donor = Path("Large.lean")
        donor.write_text("theorem useful (a b : Nat) (e : a + b < a) : False := by omega\n", "utf-8")
        target = "theorem useful : True := by sorry"
        start = target.index("by sorry")
        choices = transfer.propose(donor, self.path, target, [(0, (start, start+8))])
        self.assertFalse(choices)


    def test_batch_and_claim_map(self):
        job = dict(op="check", modules=["Demo.Main"], text="theorem ok : True := trivial\n")
        rows = self.pool.request(op="batch", requests=[job, job])["results"]
        self.assertTrue(all(r["ok"] for r in rows))
        self.assertEqual(rows[1]["mode"], "joined")
        self.assertFalse(self.pool.request(op="batch", requests=[dict(job, write=True)])["ok"])
        claims = draft.load_claims(ROOT / "examples/trade/claims.json")
        solved, paths = draft.generate(claims, [], {}, send=lambda msg: self.pool.request(**msg))
        self.assertEqual(len(solved), 3)
        self.assertTrue(all(r["ok"] for r in solved.values()), solved)
        self.assertFalse(any(p.exists() for p in paths.values()))
        draft.write_new(solved, paths)
        self.assertTrue(all("sorry" not in p.read_text("utf-8") for p in paths.values()))
        with self.assertRaises(ValueError):
            draft.write_new(solved, paths)

    def test_renamed_proof_plus_new_subgoals_share_original_coordinates(self):
        donor = Path("Original.lean")
        donor.write_text("theorem old (x : Nat) (p : x = 1) : x = 1 := by\n  exact p\n", "utf-8")
        src = ("theorem now (n : Nat) (h : n = 1) : n = 1 := by\n  sorry\n"
               "theorem second : True := by sorry\n"
               "theorem third : 42 = 42 := sorry\n")
        r = self.submit("solve", src, donor=str(donor), axioms=["now", "third"])
        self.assertTrue(r["ok"], r)
        self.assertEqual((r["sites"], r["transferred"], r["remaining"]), (3, 1, 0))
        self.assertEqual([e["line"] for e in r["edits"]], [1, 3, 4])
        self.assertIn("exact h", rewrite(src, r["edits"]))
        broken = self.submit("solve", src.replace("True", "False"), donor=str(donor))
        self.assertFalse(broken["ok"])
        self.assertEqual(broken["remaining"], 1)
        self.assertEqual(broken["pending"][0]["line"], 3)

    def test_projections_are_checked_as_terms(self):
        src = ("abbrev PairBound := {p : Nat → Nat // (∀ x, p x = x) ∧ p 0 = 0}\n"
               "theorem bound (p : PairBound) (x : Nat) : p.val x = x := by sorry\n")
        r = self.submit("solve", src, axioms=["bound"])
        self.assertTrue(r["ok"], r)
        self.assertTrue(self.submit("check", rewrite(src, r["edits"]), axioms=["bound"])["ok"])

    def test_busy_pool_assigns_new_header_to_first_free_worker(self):
        import broker
        from threading import Event
        from unittest.mock import patch
        release_second, third, overlapped = Event(), Event(), Event()
        wait = broker.wait
        def dispatch(tasks, **kw):
            release_second.set()
            return wait(tasks, **kw)
        def run(worker, jobs):
            key = jobs[0].args["modules"][0]
            if key == "Demo.A":
                if third.wait(10):
                    overlapped.set()
            elif key == "Demo.B":
                release_second.wait(10)
            else:
                third.set()
            for job in jobs:
                job.finish(True, mode="test")
        with patch.object(broker, "wait", dispatch), patch.object(broker.Worker, "run", run):
            jobs = [dict(op="check", modules=["Demo." + c], text="import Header" + c + "\n")
                    for c in "ABC"]
            self.assertTrue(self.pool.request(op="batch", requests=jobs)["ok"])
        self.assertTrue(overlapped.is_set())

    def test_sweep_independent_plans_recover_after_review(self):
        donor = Path("old/Base.lean")
        donor.parent.mkdir()
        donor.write_text("theorem first : True := True.intro\n", "utf-8")
        drafts = Path("tree")
        (drafts / "Demo").mkdir(parents=True)
        one = "theorem first : True := by sorry\n"
        two = ("theorem next (p q : Prop) (hp : p) (hq : q) : q ∧ p := by sorry\n"
               "theorem extra : 2 = 2 := by sorry\n")
        (drafts / "Demo/A.lean").write_text(one, "utf-8")
        (drafts / "Demo/B.lean").write_text(two, "utf-8")
        (drafts / "Demo/No.lean").write_text("theorem ok : True := trivial\n", "utf-8")
        # Restrict file B's search to leave one known step for review.
        def send(msg):
            for q in msg["requests"]:
                if q["modules"] == ["Demo.B"]:
                    q.update(only=True, tactics=["rfl"], donor=None)
            return self.pool.request(**msg)
        out = Path("first")
        result = sweep.run(drafts, out, donor=donor, send=send, width=1)
        self.assertFalse(result["ok"])
        self.assertEqual((result["files"], result["bodies"], result["remaining"]), (2, 2, 1))
        self.assertEqual(result["transferred"], 1)
        info = json.loads((out / "Demo/B.goals.json").read_text("utf-8"))
        self.assertEqual(info["pending"][0]["line"], 1)
        packet = brief.packet(out, tree=drafts)
        self.assertFalse(packet["partial"])
        self.assertEqual(packet["modules"][0]["plan"], "Demo/B.plan.json")
        self.assertEqual(packet["open_positions"], 1)
        plan_file = out / "Demo/B.plan.json"
        plan = json.loads(plan_file.read_text("utf-8"))
        self.assertEqual(plan, {"2": "by rfl"})
        plan["1"] = "by\n  exact ⟨hq, hp⟩"
        plan_file.write_text(json.dumps(plan), "utf-8")
        alternative = Path("alternative")
        sweep.write(alternative / "Demo/B.plan.json", {"1": ["by exact False.elim", "by rfl"]})
        done = sweep.run(drafts, Path("second"), plans=[alternative, out], send=send)
        self.assertTrue(done["ok"], done)
        self.assertEqual(done["bodies"], 3)
        self.assertFalse(brief.packet(Path("second"))["modules"])
        self.assertFalse(Path("Demo/A.lean").exists())
        self.assertEqual((drafts / "Demo/B.lean").read_text("utf-8"), two)
        with self.assertRaises(FileExistsError):
            sweep.run(drafts, out, send=send)

    def test_revise_reuses_selected_body_and_checks_new_terms(self):
        drafts = Path("drafts")
        (drafts / "Demo").mkdir(parents=True)
        proposed = Path("submitted")
        source = "theorem pair (p q : Prop) (hp : p) (hq : q) : q ∧ p := by sorry\n"
        for mod in ["A", "B"]:
            text = source if mod == "A" else source.replace("by sorry", "by\n  sorry")
            (drafts / f"Demo/{mod}.lean").write_text(text, "utf-8")
            sweep.write(proposed / f"Demo/{mod}.plan.json", {"1": "by\n  exact ⟨hp, hq⟩"})
        def send(message):
            for q in message["requests"]:
                q.update(only=True, tactics=["rfl"])
            return self.pool.request(**message)
        first = Path("first")
        result = sweep.run(drafts, first, plans=[proposed], send=send)
        self.assertEqual(result["remaining"], 2)
        goals = brief.packet(first, tree=drafts, attempts=True)
        prior = goals["modules"][0]["goals"][0]["attempt"]
        second = goals["modules"][1]["goals"][0]
        self.assertEqual(second["line"], 2)
        self.assertEqual(second["attempt"], prior)
        self.assertEqual(prior["body_line"], 2)
        self.assertEqual(prior["body"], "by\n  exact ⟨hp, hq⟩")
        self.assertNotIn("attempt", brief.packet(first)["modules"][0]["goals"][0])
        current = Path("corrected")
        with self.assertRaisesRegex(ValueError, "No matching"):
            revise.run(first, {"Demo.A": {"1": {"unrelated": "a"}}}, current, drafts)
        self.assertFalse(current.exists())
        edits = {"Demo.A": {"1": "by rfl"}, "Demo.*": {"*": {"hp, hq": "hq, hp"}}}
        info = revise.run(first, edits, current, drafts)
        self.assertEqual(info["proofs"], 2)
        self.assertEqual(info["scope"], "proposals")
        done = sweep.run(drafts, Path("second"), plans=[current], send=send)
        self.assertTrue(done["ok"])
        self.assertEqual(done["bodies"], 2)
        self.assertEqual((drafts / "Demo/A.lean").read_text("utf8"), source)
        (drafts / "Demo/A.lean").write_text(source+"-- changed\n", "utf-8")
        with self.assertRaisesRegex(ValueError, "Stale"):
            revise.run(first, edits, Path("stale"), drafts)
        self.assertFalse(Path("stale").exists())

    def test_sweep_rejects_stale_module_result(self):
        src = "theorem t : True := by sorry\n"
        q = dict(modules=["Demo.Main"], text=src)
        r = sweep.export(Path("output"), self.path, q, dict(mode="solve", source_sha256="stale"))
        self.assertEqual(r["errors"], 1)
        self.assertFalse(Path("output").exists())

    def test_malformed_suggestion_reports_actual_parser_error(self):
        src = "theorem target (p : Prop) : p := by sorry\n"
        bad = self.submit("solve", src, plan={"1": "by exact (True.intro"}, only=True)
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["edits"], [])
        msg = bad["rejected"][0]["errors"][0]
        self.assertIn("error", msg)
        self.assertNotIn("Expected one proof", msg)

    def test_claim_donors_check_merged_imports(self):
        f = Path("Donor.lean")
        f.write_text("theorem one : True := True.intro\ntheorem two : True := one\n", "utf-8")
        claims = [dict(id="a", module="M", declaration="one", type="True", depends=[]),
                  dict(id="b", module="N", declaration="two", type="True", depends=["a"])]
        results, paths = draft.generate(claims, [], {}, donor=str(f), send=lambda x: self.pool.request(**x))
        self.assertEqual(len(paths), 2, results)
        self.assertTrue(all(r["transferred"] == 1 for r in results.values()), results)
        self.assertTrue(all(r["ok"] for r in results.values()), results)

    def test_bad_proof_blocks_dependents(self):
        rows = [dict(id="a", module="M", declaration="no", type="False", depends=[]),
                dict(id="b", module="N", declaration="yes", type="True", depends=["a"])]
        results, paths = draft.generate(rows, [], {}, send=lambda msg: self.pool.request(**msg))
        self.assertFalse(paths)
        self.assertEqual(results["N"]["blocked_by"], ["M"])
        self.assertEqual(results["N"]["proposed"], ["b"])
        self.assertFalse(results["N"]["ok"])
        with self.assertRaises(ValueError):
            draft.write_new(results, paths)
        self.assertIn("⊢ False", results["M"]["pending"][0]["goal"])
