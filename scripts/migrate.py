"""Move old proofs into a revised checkout and strictly check the assembled target graph."""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from contextlib import chdir
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import time

import audit
import graph
import paper
import port
import recover
import sweep
import transfer


def inventory(root, *, project=False):
    """Textual candidates only. Lean determines the actual declaration and proof ranges."""
    rows = []
    files = transfer.sources(root)
    if project:
        libs = graph.options(root)
        files = (f for lib in libs for f in [root / (lib + ".lean"), *sorted((root / lib).rglob("*.lean"))]
                 if f.is_file())
    for f in files:
        if root.is_dir() and not f.resolve().is_relative_to(root):
            raise ValueError("Found an external Lean source")
        relative = f.relative_to(root) if root.is_dir() else Path(f.name)
        text = f.read_text("utf-8-sig")
        cursor, line = 0, 1
        for head, signature, pos, body in transfer.declarations(text, holes=True):
            line += text.count("\n", cursor, head.start())
            cursor = head.start()
            rows.append(dict(module=".".join(relative.with_suffix("").parts), name=head["name"],
                             line=line, proof_line=line+text.count("\n", cursor, pos),
                             signature=graph.key(signature), body=graph.key(body),
                             placeholder=bool(transfer.HOLE.fullmatch(body))))
    return rows


def delta(before, after):
    """Do not infer renames from a common short name or ambiguous signature."""
    remaining, old = set(range(len(before))), defaultdict(list)
    for i, r in enumerate(before):
        old[r["module"], r["name"]].append(i)
    changes = []
    for r in after:
        matches = old[r["module"], r["name"]]
        if len(matches) != 1 or matches[0] not in remaining:
            kind = "ambiguous" if matches else "added"
        else:
            i, = matches
            remaining.remove(i)
            was = before[i]
            kind = ("statement" if r["signature"] != was["signature"] else
                    "proof" if r["body"] != was["body"] else "unchanged")
        changes.append(dict(r, change=kind))
    for i in sorted(remaining):
        row = before[i]
        kind = "ambiguous" if len(old[row["module"], row["name"]]) > 1 else "removed"
        changes.append(dict(row, change=kind))
    return changes


def source_key(root):
    sources = []
    for lib in sorted(graph.options(root)):
        for f in [root / (lib + ".lean"), *sorted((root / lib).rglob("*.lean"))]:
            if f.is_file():
                sources.append((f.relative_to(root).as_posix(), graph.fingerprint(f)))
    return graph.key(graph.config_hash(root), sources)


def text_changes(indexes):
    if not indexes:
        return None
    for p in indexes:
        paper.Passages(p)  # Reject stale excerpts, including PDFs with unchanged extracted text.
    return paper.changes(*map(paper.read, indexes))


def run(targets, cache, out, donor, *, claims=None, indexes=None, jobs=3, budget=8000, portable=False,
        checkpoint=False, plans=None):
    start = time.perf_counter()
    root = Path.cwd().resolve()
    donor, cache, out = [p.resolve() for p in (donor, cache, out)]
    plans = [p.resolve() for p in plans or []]
    if out.is_relative_to(donor) or root.is_relative_to(donor) or out.is_relative_to(cache):
        raise ValueError("Keep the revision and outputs separate from the previous tree and cache")
    if out.is_relative_to(root):
        raise ValueError("Select a fresh output outside the revision")
    port.validate_options(root, targets, cache, out, donor, plans, jobs, budget)
    before = (port.donor_digest(donor), source_key(root))
    changes = delta(inventory(donor), inventory(root, project=True))
    typed = audit.load_claims(claims) if claims else None
    paper_changes = text_changes(indexes)
    if claims and indexes:
        source = claims.parent / json.loads(claims.read_text("utf-8-sig"))["paper"].strip()
        if source.resolve() != Path(paper.read(indexes[1])["source"]).resolve():
            raise ValueError("Map and revision index must refer to the same paper")
    args = dict(donor=donor, jobs=jobs, budget=budget, portable=portable, split=True, fix=True,
                checkpoint=checkpoint, claims=typed, allow_complete=True)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent, prefix="ls-move-") as tmp, transfer.prepared(donor):
        work = Path(tmp) / "first"
        trial = port.run(targets, cache, work, plans=plans, **args)
        recovered, diagnosis = None, None
        if trial.get("declaration_errors"):
            # Pay for command-range recovery only on broken revisions. A malformed
            # statement must stay open even when its siblings are provable.
            isolated = Path(tmp) / "isolated"
            try:
                recovered = recover.run(targets, cache, isolated, jobs=jobs, portable=portable)
            except ValueError as exc:
                diagnosis = str(exc)
            if recovered and recovered["isolated"]:
                work = Path(tmp) / "second"
                with chdir(isolated / "draft"):
                    trial = port.run(targets, cache, work, plans=[isolated / "attempts"], **args)
                if not trial["ok"]:
                    isolated.rename(work / "isolated")
                if plans:
                    diagnosis = "Original line-indexed plans require review after isolating invalid bodies"
        summary = json.loads((work / "summary.json").read_text("utf-8"))
        imports = [dict(module=m["module"], preflight=m["complete"], **o)
                   for m in summary["modules"] for o in m.get("origins", [])]
        if before != (port.donor_digest(donor), source_key(root)):
            raise ValueError("The source trees changed during migration")
        if claims and typed != audit.load_claims(claims):
            raise ValueError("The reviewed targets changed during migration")
        if indexes and paper_changes != text_changes(indexes):
            raise ValueError("The paper indexes changed during migration")
        result = dict(ok=trial["ok"], scope=trial["scope"], targets=targets, audit=trial.get("audit"),
                      project="project" if trial["ok"] else None, donor_candidates_accepted=len(imports),
                      verified_imports=len(imports) if trial["ok"] else 0,
                      recognized_changes=dict(Counter(r["change"] for r in changes)),
                      ready=trial["ready"], blocked_by=trial["blocked_by"],
                      declaration_errors=trial.get("declaration_errors", {}), pending_sites=trial["remaining"],
                      recovery=recovered, review=diagnosis, seconds=round(time.perf_counter()-start, 3))
        sweep.write(work / "migration.json", dict(result, schema="leansprint-migration-v1",
                    source_fingerprints=dict(previous=before[0], revision=before[1]),
                    inventory_scope="conventional theorem headers, textual comparison only",
                    declarations=changes, proposals=imports, paper_changes=paper_changes))
        work.rename(out)
    return result


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("targets", nargs="+")
    cli.add_argument("--from", dest="donor", type=Path, required=True)
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--claims", type=Path, help="Also verify these reviewed Lean types against real imports")
    cli.add_argument("--indexes", type=Path, nargs=2, metavar=("OLD", "NEW"))
    cli.add_argument("--plans", type=Path, action="append")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--budget", type=int, default=8000)
    cli.add_argument("--portable", action="store_true")
    cli.add_argument("--checkpoint", action="store_true")
    result = run(**vars(cli.parse_args(argv)))
    print(json.dumps(result, ensure_ascii=False))
    return int(not result["ok"])
