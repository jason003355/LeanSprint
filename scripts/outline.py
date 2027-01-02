"""Turn a paper into traceable proof steps, then feed checked names into draft."""
from __future__ import annotations

import argparse
from bisect import bisect_right
import json
from pathlib import Path
import re

from audit import load_claims
from batch import name
from engine import call
from paper import (LABELLED, build, document, fingerprint, label, refs, visible)

SCHEMA = "leansprint-outline-v1"
FORMULA = re.compile(r"(?<!\\)(?:\$\$.*?(?<!\\)\$\$|\$[^\n$]+?(?<!\\)\$|"
                     r"\\\(.*?\\\)|\\\[.*?\\\]|\\begin\{(?:align|equation)\*?\}.*?"
                     r"\\end\{(?:align|equation)\*?\})", re.S)
BREAK = re.compile(r"(?<=[.!?。！？;；])(?:[ \t\n]+|(?=[\u4e00-\u9fff]))|\n\s*\n+"
                   r"|(?=\\item\b|(?m:^[ \t]*(?:(?:Step|Case)\s+\w+|[0-9]+[.)]\s|[-•]\s)))")
LEAN_NAME = re.compile(r"(?<![\w.])(?:[A-Z][A-Za-z0-9_']*\.)+[a-zA-Z][A-Za-z0-9_']*"
                       r"|(?<!\w)[a-z][a-zA-Z0-9']*_[a-z][a-zA-Z0-9_']*")
# Fixed vocabulary. Neither extracted text nor suggested library matches are run as code.
RULES = (
    (r"\binduct(?:ion|ive|ively)\b|归纳", "induction", ("Nat.rec",), ("(intro n; induction n <;> simp_all)",)),
    (r"\bcontradiction\b|反证", "contradiction", (), ("(intros; by_contra h; grind)",)),
    (r"\bcases?\b|分情况|分类讨论", "cases", (), ("(intros; grind)",)),
    (r"\b(?:both directions|if and only if|equivalen\w*)\b|当且仅当", "equivalence", ("Iff.intro",),
     ("(intros; constructor <;> grind)",)),
    (r"\bextensionality\b|外延", "extensionality", ("funext", "Set.ext"), ("(intros; ext; simp_all)",)),
    (r"\b(?:triangle inequality|absolute value)\b|三角不等式|绝对值|\\abs\b", "absolute value",
     ("abs_add_le", "abs_nonneg", "abs_sub_le"), ()),
    (r"\b(?:square[ds]?|nonnegative)\b|非负|平方|(?:\^\{?2\}?)", "nonnegative",
     ("sq_nonneg", "mul_self_nonneg"), ("(intros; positivity)", "(intros; nlinarith)")),
    (r"\b(?:expand\w*|factor\w*|polynomial|rearrang\w*)\b|展开|因式", "algebra",
     ("add_mul", "mul_add", "add_sq"), ("(intros; ring)", "(intros; nlinarith)")),
    (r"\b(?:add\w*|subtract\w*|inequalit\w*|bound\w*|linear\w*)\b|不等式|相加|相减", "linear bounds",
     ("add_le_add", "le_trans"), ("(intros; linarith)",)),
    (r"\b(?:divisi\w*|divisib\w*|divid\w*)\b|整除", "division", ("Nat.mul_div_cancel", "Nat.dvd_of_mod_eq_zero"),
     ("(intros; omega)",)),
    (r"\b(?:injectiv\w*|one-to-one)\b|单射", "injectivity", ("Function.Injective",), ("(intros; grind)",)),
    (r"\b(?:subset|union|intersection)\b|交集|并集|子集", "sets", ("Set.Subset.trans", "Set.mem_union",
     "Set.mem_inter_iff"), ("(intros; simp_all; grind)",)),
    (r"\b(?:finite sum|summing|sum over)\b|求和|\\sum\b", "finite sum",
     ("Finset.sum_add_distrib", "Finset.sum_le_sum", "Finset.sum_congr"), ()),
    (r"\b(?:continuous\w*|continuity)\b|连续", "continuity", ("Continuous.comp", "Continuous.add"),
     ("(intros; fun_prop)",)),
    (r"\b(?:monoton\w*|increasing|decreasing)\b|单调", "monotonicity",
     ("Monotone.comp", "Antitone.comp"), ("(intros; gcongr)",)),
    (r"\b(?:converge\w*|limit)\b|收敛|极限", "limit", ("Filter.Tendsto.comp", "tendsto_nhds_unique"), ()),
    (r"\b(?:compact\w*|maximum|minimum)\b|紧集|最大值|最小值", "extrema",
     ("IsCompact.exists_isMaxOn", "IsCompact.exists_isMinOn"), ()),
    (r"\b(?:substitut\w*|rewrit\w*|simplif\w*)\b|代入|化简", "rewrite", (),
     ("(intros; simp_all)",)),
)
STRATEGIES = {k: strategies for _, k, _, strategies in RULES}


def unique(xs):
    return list(dict.fromkeys(xs))


def cues(sentence):
    tags, queries = [], LEAN_NAME.findall(sentence)
    for pattern, tag, terms, _ in RULES:
        if re.search(pattern, sentence, re.I):
            tags.append(tag)
            queries.extend(terms)
    return tags, unique(q for q in queries if len(q) <= 160)


def fragments(raw):
    """Find offsets in the original, including multiline display math."""
    mask = list(raw)
    for m in FORMULA.finditer(raw):
        mask[m.start():m.end()] = "~" * len(m[0])
    clean = "".join(mask)
    clean = re.sub(r"(?i)\b(?:e\.g|i\.e|eq|fig|cf|resp)\.", lambda m: "_" * len(m[0]), clean)
    cursor = 0
    for m in BREAK.finditer(clean):
        if raw[cursor:m.start()].strip():
            yield cursor, m.start()
        cursor = m.end()
    if raw[cursor:].strip():
        yield cursor, len(raw)


def steps(text, spans, pages, starts, tex):
    result = []
    for proof_number, (a, b) in enumerate(spans, 1):
        raw = visible(text[a:b]) if tex else text[a:b]
        raw = re.sub(r"\\(?:begin|end)\s*\{proof\}(?:\s*\[[^\]]*\])?",
                     lambda m: " " * len(m[0]), raw)
        raw = re.sub(r"(?i)^\s*[*_]*(?:proof\b|证明)[.:：。*_ ]*", lambda m: " " * len(m[0]), raw)
        for offset, end in fragments(raw):
            block = raw[offset:end]
            snippet = block.strip()
            if not snippet or not re.search(r"[\w\d]", snippet):
                continue
            start = a + offset + len(block) - len(block.lstrip())
            stop = start + len(snippet)
            lines = [bisect_right(starts, x) for x in (start, stop-1)]
            tags, queries = cues(snippet)
            cited = sorted(refs(snippet) | {label(m) for m in LABELLED.finditer(snippet)})
            row = dict(step=len(result)+1, proof=proof_number, lines=lines, span=[start, stop],
                       text=snippet, formulas=FORMULA.findall(snippet), cites=cited,
                       methods=tags, queries=queries)
            if pages:
                row["pages"] = [bisect_right(pages, n) for n in lines]
            result.append(row)
    return result


def search(queries, imports, send):
    resolved = {}
    for i in range(0, len(queries), 32):
        batch = queries[i:i+32]
        reply = send(dict(op="find", queries=batch, imports=imports, limit=3))
        if not reply.get("ok") or [r["query"] for r in reply.get("results", [])] != batch:
            raise ValueError(reply.get("output") or "Incomplete library lookup")
        resolved.update((r["query"], r) for r in reply["results"])
    return resolved


def make(index, *, claims=None, imports=None, send=call):
    source = Path(index["source"])
    text, meta, _ = document(source)
    if fingerprint(text) != index["sha256"] or index.get("pdf_sha256") != meta.get("pdf_sha256"):
        raise ValueError("The source changed during extraction")
    starts = [0, *(m.end() for m in re.finditer("\n", text))]
    rows, notes, terms = {}, list(index["notes"]), []
    assigned = {r["id"]: r for r in claims or []}
    for key, row in index["claims"].items():
        a, b = row["statement"]
        proof = steps(text, row["proofs"], meta.get("page_starts"), starts, source.suffix.lower() == ".tex")
        tags, queries = cues(text[a:b])
        queries = unique([*(q for s in proof for q in s["queries"]), *queries])[:24]
        terms.extend(queries)
        used = unique([*row["depends"], *(k for s in proof for k in s["cites"]
                                          if k != key and k in index["claims"])])
        entry = dict(statement=text[a:b].strip(), lines=[bisect_right(starts, x) for x in (a, b-1)],
                     steps=proof, depends=used, queries=queries,
                     methods=unique([*(t for s in proof for t in s["methods"]), *tags]))
        if key in assigned:
            entry["target"] = assigned[key]
            missing = sorted(set(used) - set(assigned[key]["depends"]))
            if missing:
                notes.append(dict(label=key, reason="review unmapped citations", citations=missing))
        rows[key] = entry
    if missing := (set(assigned) - set(rows)):
        raise ValueError(f"No source passage for {sorted(missing)}. Check labels or use --map.")
    found = search(unique(terms), imports, send) if imports else {}
    return dict(schema=SCHEMA, scope="review_proposals", source=index["source"], sha256=index["sha256"],
                pdf_sha256=index.get("pdf_sha256"), imports=imports or [], library=found, claims=rows, notes=notes)


def hints(path, paper, rows, imports):
    packet = json.loads(path.read_text("utf-8-sig"))
    if packet.get("schema") != SCHEMA or Path(packet["source"]).resolve() != paper.resolve():
        raise ValueError("Use an outline for this paper")
    text, meta, _ = document(paper)
    if packet["sha256"] != fingerprint(text) or packet.get("pdf_sha256") != meta.get("pdf_sha256"):
        raise ValueError("The paper changed. Regenerate the outline.")
    if packet["imports"] and packet["imports"] != imports:
        raise ValueError("Use the same imports as the outline")
    result = {}
    for row in rows:
        item = packet["claims"].get(row["id"])
        if not item or item.get("target", row) != row:
            raise ValueError(f"Source or target changed for {row['id']}. Refresh the outline.")
        proposals = []
        for term in item["queries"]:
            hit = packet["library"].get(term, {})
            if hit.get("exact") and LEAN_NAME.fullmatch(term) and len(term) <= 160:
                proposals.append(f"(intros; apply {name(term)} <;> assumption)")
        result[row["id"]] = unique([*proposals[:3], *(s for tag in item["methods"]
                                                     for s in STRATEGIES.get(tag, ()))])[:8]
    return result


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path)
    cli.add_argument("--map", type=Path, help="Use explicit line ranges for ambiguous headings")
    cli.add_argument("--claims", type=Path, help="Reviewed Lean target map")
    cli.add_argument("--resolve", action="store_true", help="Look up imported declarations in the project server")
    cli.add_argument("--import", dest="imports", type=name, action="append")
    cli.add_argument("--index", type=Path, help="Also write a passage index for draft or paper diff")
    cli.add_argument("--out", type=Path)
    args = cli.parse_args(argv)
    claims = load_claims(args.claims) if args.claims else None
    if args.claims and (args.claims.parent / json.loads(
            args.claims.read_text("utf-8-sig"))["paper"].strip()).resolve() != args.source.resolve():
        cli.error("The claim map refers to a different paper")
    index = build(args.source, mapping=args.map, auto=True)
    result = make(index, claims=claims, imports=(args.imports or ["Mathlib"]) if args.resolve else None)
    for path in [args.out, args.index]:
        if path and (path.exists() or path.is_symlink()):
            cli.error(f"Choose a new output path: {path}")
    if args.out and args.index and args.out.resolve() == args.index.resolve():
        cli.error("Choose separate paths for the outline and passage index")
    for path, data in [(args.index, index), (args.out, result)]:
        if path:
            with path.open("x", encoding="utf-8", newline="\n") as f:
                json.dump(data, f, ensure_ascii=False, indent=2)
                f.write("\n")
    print(json.dumps(dict(scope=result["scope"], claims=len(result["claims"]),
                          queries=len(result["library"]), notes=result["notes"], out=str(args.out))
                     if args.out else result, ensure_ascii=False))
    return 0
