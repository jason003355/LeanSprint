"""Source passages and their connections to Lean declarations are reading aids only."""
import io
from importlib.util import find_spec
import json
from contextlib import redirect_stdout
from pathlib import Path
import os
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import draft
import paper
import work
import sweep


class Paper(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.addCleanup(os.chdir, Path.cwd())
        os.chdir(tmp.name)
        self.source = Path("source.tex")
        self.links = Path("map.md")
        self.idx = Path("index.json")

    def save(self, f, s):
        f.write_text(s, "utf-8")

    def write(self, name, text):
        self.save(Path(name + ".lean"), text)

    def test_pdf_page_selection(self):
        self.assertEqual(paper.page_selection("3,1-2,3", 3), [3, 1, 2])
        for invalid in ("", "2-", "1-4", "0", "3-2", "-1", "3,,1"):
            with self.assertRaises(ValueError):
                paper.page_selection(invalid, 3)

    @unittest.skipUnless(find_spec("pymupdf"), "optional PDF reader")
    def test_pdf_index_pages_images_and_changed_graphics(self):
        import pymupdf
        pdf = Path("notes.pdf")
        with pymupdf.open() as doc:
            doc.new_page().insert_text((72, 72), "LEMMA1. First statement")
            doc.new_page().insert_text((72, 72), "Proof. First step", render_mode=3)
            doc.new_page().insert_text((72, 72), "Last step")
            doc.new_page()
            doc.save(str(pdf))
        with redirect_stdout(io.StringIO()) as buf:
            paper.main([str(pdf)])
        outline = json.loads(buf.getvalue())
        self.assertEqual(outline["page_first_lines"], [1, 2, 3, 4])
        self.assertEqual([x["page"] for x in outline["possible_headings"]], [1, 2])
        self.assertEqual([x["page"] for x in outline["notes"]], [2, 4])
        with redirect_stdout(io.StringIO()) as buf:
            paper.main([str(pdf), "--pages", "2-3", "--images", "images"])
        self.assertIn("2  Proof. First step", buf.getvalue())
        self.assertNotIn("First statement", buf.getvalue())
        self.assertEqual({f.name for f in Path("images").iterdir()}, {"page-2.png", "page-3.png"})
        self.assertGreater(pymupdf.Pixmap("images/page-3.png").width, 0)
        mapping = {"L": dict(statement=[1, 1], proofs=[[2, 3]], lean=["Demo#step"])}
        self.save(self.links, json.dumps(mapping))
        old = paper.build(pdf, mapping=self.links)
        self.save(self.idx, json.dumps(old))
        check = paper.Passages(self.idx)
        target = {}
        check.attach(target, "Demo", "step")
        passage = check.packet()["excerpts"]["L"]["proofs"][0]
        self.assertEqual(passage["pages"], [2, 3])
        self.assertEqual(passage["inspect_images"], [2])
        self.assertIn("Last step", passage["text"])
        with pymupdf.open(str(pdf)) as doc:
            doc[0].draw_line((20, 20), (40, 20))
            changed = doc.tobytes()
        pdf.write_bytes(changed)
        new = paper.build(pdf, mapping=self.links)
        self.assertTrue(paper.changes(old, new)["pdf_changed"])
        with self.assertRaisesRegex(ValueError, "paper changed"):
            paper.Passages(self.idx)
        self.save(self.links, json.dumps({"empty": dict(statement=[4, 4])}))
        with self.assertRaisesRegex(ValueError, "Empty PDF passage"):
            paper.build(pdf, mapping=self.links)

    def test_detached_and_nested_proofs_changed_dependency(self):
        self.save(self.source, r"""
% \begin{lemma}\label{not-real}\end{lemma}
\begin{theorem}\label{th:a} Rate $1\%$. \end{theorem}
\begin{lemma}\label{l:b} By \ref{th:a}. \end{lemma}
\begin{proof}Yes.\end{proof}
\begin{proof}[Proof of \eqref{eq:X} and \ref{th:a}]
\begin{lemma}\label{l:c} nested \end{lemma}
\begin{proof}Inside.\end{proof}
A final step.\end{proof}
\begin{proof}[Second proof of \ref{th:a}]Again.\end{proof}
\begin{proof}[Proof of \ref{l:b} and \ref{l:c}]Ambiguous.\end{proof}
""")
        old = paper.build(self.source)
        self.assertEqual(len(old["claims"]["th:a"]["proofs"]), 2)
        self.assertEqual(len(old["notes"]), 1)
        self.assertEqual(set(old["claims"]), {"th:a", "l:b", "l:c"})
        self.save(self.idx, json.dumps(old))
        index = paper.Passages(self.idx)
        self.assertIn("final step", index.fetch("th:a")["proofs"][0]["text"])
        self.assertNotIn("final step", index.fetch("l:c")["proofs"][0]["text"])
        self.save(self.source, self.source.read_text("utf-8").replace("Again", "A third argument"))
        delta = paper.changes(old, paper.build(self.source))
        self.assertEqual(delta["changed"], {"th:a": ["proof"]})
        self.assertEqual(delta["downstream"], ["l:b"])
        with self.assertRaisesRegex(ValueError, "paper changed"):
            paper.Passages(self.idx)

    def test_plain_text_uses_explicit_line_ranges_and_limits_prompt_size(self):
        self.source = Path("source.txt")
        self.save(self.source, "Text\nProve the identity\n" + "α" * 9000 + "\nextra")
        self.save(self.links, json.dumps({"id": dict(statement=[2, 2], proofs=[[3, 3]], lean=["Demo#*"])}))
        with redirect_stdout(io.StringIO()):
            paper.main([str(self.source), "--map", str(self.links), "--out", str(self.idx)])
        index = paper.Passages(self.idx)
        x, y = {}, {}
        index.attach(x, "Demo", "lemma1")
        index.attach(y, "Demo", "lemma2")
        self.assertEqual(x, y)
        data = index.packet()["excerpts"]
        self.assertEqual(list(data), ["id"])
        self.assertTrue(data["id"]["proofs"][0]["truncated"])
        self.assertEqual(index.fetch("id", full=True)["proofs"][0]["text"].strip(), "α" * 9000)
        self.assertEqual(index.fetch("id", full=True)["statement"]["lines"], [2, 2])
        for broken in ([0, 3], [1, 5], [4, 3], "3"):
            with self.assertRaises(ValueError):
                paper.manual({}, "a\nb\nc\nd", {"k": dict(statement=broken)})

    def test_links_are_resolved_by_name_even_with_inner_let(self):
        self.save(self.source, r"\begin{lemma}\label{key} Test.\end{lemma}")
        self.save(self.links, "| `key` | [closeIt](First.lean#L2) [P.closeIt](First.lean#L99) |")
        self.write("First", "import Base\nnamespace P\n"
                   "theorem closeIt : let n := 0; n = 0 := by sorry\nend P\n"
                   "namespace Q\ntheorem closeIt : True := by sorry\nend Q\n")
        self.write("Base", "theorem aux : True := by sorry\n")
        data = paper.build(self.source, links=self.links)
        self.assertEqual(len(data["notes"]), 1)
        self.assertEqual(data["claims"]["key"]["lean"], ["First#P.closeIt"])
        self.assertEqual(data["nearby"]["Base"], {"key": ["Base", "First"]})

    def test_work_excerpts_are_separate_from_nearby_claims(self):
        self.save(self.source, r"\begin{lemma}\label{key} Test.\end{lemma}" "\n"
                  r"\begin{proof}Translate this argument.\end{proof}")
        self.save(self.links, "| `key` | [P.closeIt](First.lean) |")
        code = ("namespace P\ntheorem aux : True := by sorry\n"
                "theorem closeIt : let n := 0; n = 0 := by sorry\nend P\n")
        self.write("First", code)
        self.save(self.idx, json.dumps(paper.build(self.source, links=self.links)))
        out = Path("out")
        row = dict(module="First", complete=False, source_sha256=sweep.digest(code),
                   positions=2, remaining=2, errors=0, skipped=0)
        sweep.write(out / "First.plan.json", {})
        sweep.write(out / "First.goals.json", dict(row, pending=[
            dict(line=2, column=26, goal="⊢ True"), dict(line=3, column=45, goal="⊢ 0 = 0")],
            rejected=[], facts=[]))
        self.save(out / "stream.jsonl", json.dumps(dict(entry=row, waiting_on=[], live="scan")) + "\n")
        resp = work.run(out, worker="a", facts=0, paper=self.idx)
        group = resp["packet"]["modules"][0]
        self.assertNotIn("paper", group["goals"][0])
        self.assertEqual(group["goals"][1]["paper"], ["key"])
        self.assertEqual(group["related_claims"]["import_distance"], 0)
        self.assertIn("Translate", resp["packet"]["paper"]["excerpts"]["key"]["proofs"][0]["text"])
        self.save(self.source, "changed")
        with self.assertRaisesRegex(ValueError, "paper changed"):
            work.run(out, submit_ticket=resp["assignment"]["ticket"], edits={}, paper=self.idx)
        self.assertEqual(work.run(out, worker="a")["assignment"], resp["assignment"])

    def test_draft_by_claim_id(self):
        self.save(self.source, r"\begin{lemma}\label{key} Test.\end{lemma}")
        self.save(self.idx, json.dumps(paper.build(self.source)))
        row = dict(id="key", declaration="claim", module="A", type="True", depends=[])
        self.save(Path("claims.json"), json.dumps(dict(paper="source.tex", claims=[row])))
        buf = io.StringIO()
        result = {"A": dict(ok=False, pending=[dict(claim="key")])}
        with patch.object(draft, "generate", return_value=(result, {})), redirect_stdout(buf):
            self.assertEqual(draft.main(["claims.json", "--paper", str(self.idx)]), 1)
        output = json.loads(buf.getvalue())
        self.assertEqual(output["modules"]["A"]["pending"][0]["paper"], ["key"])
        self.assertEqual(list(output["paper"]["excerpts"]), ["key"])


if __name__ == "__main__":
    unittest.main()
