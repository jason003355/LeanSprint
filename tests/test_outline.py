"""Paper extraction identifies candidates. These tests keep the trust boundary explicit."""
from pathlib import Path
import json
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import audit
import outline
import paper


class Steps(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory(prefix="outline 论文 ")
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)

    def test_numbered_plain_text(self):
        raw = ("## Lemma 1\nA statement.\n**Proof.** Add both sides. Thus $a=1.5$.\n"
               "## Theorem 2\nAnother statement.\nProof. Lemma 1 implies $a^2 ≥ 0$.\n"
               "Expand the square. □\nThis is outside the proof.")
        path = self.root / "article.md"
        path.write_text(raw, "utf-8")
        index = paper.build(path, auto=True)
        self.assertEqual(index["claims"]["Theorem 2"]["depends"], ["Lemma 1"])
        entry = outline.make(index)["claims"]["Theorem 2"]
        self.assertEqual(entry["lines"], [4, 5])
        self.assertEqual(len(entry["steps"]), 2)
        self.assertIn("nonnegative", entry["methods"])
        self.assertIn("algebra", entry["methods"])
        self.assertEqual(entry["steps"][0]["lines"], [6, 6])
        self.assertEqual(entry["steps"][0]["formulas"], ["$a^2 ≥ 0$"])
        self.assertEqual(entry["steps"][0]["cites"], ["Lemma 1"])
        for step in entry["steps"]:
            a, b = step["span"]
            self.assertEqual(raw[a:b], step["text"])
            self.assertNotIn("outside", step["text"])

    def test_chinese_headings_and_duplicate_number(self):
        text = "定理1。对任意自然数成立。\n证明：数学归纳。由此可知。证毕\n引理2：推论\n证明：由定理1即得。"
        mapping, _ = paper.numbered(text)
        self.assertEqual(mapping["引理2"]["depends"], ["定理1"])
        self.assertEqual(mapping["定理1"]["proofs"], [[2, 2]])
        with self.assertRaisesRegex(ValueError, "Ambiguous"):
            paper.numbered("Theorem 2. True\nTheorem 2. Different")

    def test_tex_separate_proof_and_references(self):
        path = self.root / "source.tex"
        path.write_text(r"""\begin{lemma}\label{A} Claim A. \end{lemma}
\begin{theorem}\label{B} Claim B. \end{theorem}
\begin{proof}[Proof of \ref{B}]
Use \ref{A}. Then \(x^2\) is nonnegative.
\end{proof}""", "utf-8")
        data = outline.make(paper.build(path, auto=True))["claims"]
        self.assertEqual(data["A"]["steps"], [])
        self.assertEqual(data["B"]["steps"][0]["cites"], ["A"])
        self.assertEqual(data["B"]["steps"][1]["formulas"], [r"\(x^2\)"])

    def test_stale_or_altered_targets(self):
        src = self.root / "source.md"
        raw = "Lemma 1. True\nProof. Use Nat.add_zero, then simplify."
        src.write_text(raw, "utf-8")
        row = dict(id="Lemma 1", module="A", declaration="a", type="True", depends=[])
        def lookup(r):
            self.assertEqual(r["imports"], ["Init"])
            return dict(ok=True, results=[dict(query=q, exact=True, matches=[]) for q in r["queries"]])
        data = outline.make(paper.build(src, auto=True), imports=["Init"], claims=[row], send=lookup)
        packet = self.root / "outline.json"
        packet.write_text(json.dumps(data), "utf-8")
        hints = outline.hints(packet, src, [row], ["Init"])
        self.assertIn("Nat.add_zero", hints["Lemma 1"][0])
        with self.assertRaisesRegex(ValueError, "same imports"):
            outline.hints(packet, src, [row], ["Mathlib"])
        with self.assertRaisesRegex(ValueError, "target changed"):
            outline.hints(packet, src, [dict(row, type="False")], ["Init"])
        src.write_text(raw+"!", "utf-8")
        with self.assertRaisesRegex(ValueError, "paper changed"):
            outline.hints(packet, src, [row], ["Init"])

    def test_lookup_is_batched_and_tolerates_no_match(self):
        seen = []
        def query(req):
            seen.append(len(req["queries"]))
            return dict(ok=True, results=[dict(query=q, exact=False, matches=[]) for q in req["queries"]])
        results = outline.search([f"n{i}" for i in range(72)], ["Init"], query)
        self.assertEqual((len(results), seen), (72, [32, 32, 8]))

    def test_no_leakage_from_unsupported_headings(self):
        path = self.root / "article.txt"
        path.write_text("Theorem A. Unnumbered.\nProof. lorem", "utf-8")
        with self.assertRaisesRegex(ValueError, "explicit"):
            paper.build(path, auto=True)
        with self.assertRaisesRegex(ValueError, "No source"):
            outline.make(paper.build(ROOT / "examples/paper.md", auto=True), claims=[dict(id="extra")])
        mapped = audit.load_claims(ROOT / "examples/claims.json")
        paper_data = paper.build(ROOT / "examples/paper.md", auto=True)
        self.assertEqual(len(outline.make(paper_data, claims=mapped)["claims"]), 2)
