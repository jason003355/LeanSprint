"""Turn a reviewed claim map into checked proof drafts using one project session."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import time

from audit import load_claims
from batch import name
from engine import call
from graph import plan
from paper import Passages
from solve import digest, rewrite


def schedule(rows):
    by_id = {r["id"]: r for r in rows}
    groups = defaultdict(list)
    for r in rows:
        groups[r["module"]].append(r)
    deps = {m: list(dict.fromkeys(by_id[d]["module"] for r in group for d in r["depends"]
                                 if by_id[d]["module"] != m)) for m, group in groups.items()}
    order, _, _ = plan(deps, list(groups))
    return groups, deps, order


def draft(group, imports, declarations, hints):
    """Preserve the mapped types verbatim. Every editable line contains one proof."""
    lines = ["import " + m for m in dict.fromkeys(imports)]
    sites, proposals = {}, []
    for row in group:
        lines.extend(["", f"theorem {row['declaration']} : {row['type']} := by", "  sorry"])
        sites[len(lines)] = row["id"]
        tactics = list(hints.get(row["id"], ()))
        if row["depends"]:
            previous = ", ".join(declarations[d] for d in row["depends"])
            tactics.extend([f"(intros; solve_by_elim [{previous}])", f"grind [{previous}]"])
        tactics.append("(intros; omega)")
        proposals.append(dict(line=len(lines), tactics=tactics))
    return "\n".join(lines) + "\n", sites, proposals


def generate(rows, imports, hints, *, donor=None, proofs=None, send=call):
    """Work across the dependency graph. An open parent keeps all consumers provisional."""
    groups, deps, order = schedule(rows)
    declarations = {r["id"]: r["declaration"] for r in rows}
    if proofs is None:
        proofs = {}
    if not isinstance(proofs, dict):
        raise ValueError("Expected a JSON object mapping claim IDs to complete proof bodies")
    if unknown := (set(hints) | set(proofs)) - set(declarations):
        raise ValueError(f"Unknown claim IDs: {sorted(unknown)}")
    if set(imports).intersection(groups):
        raise ValueError("Only import existing prerequisites outside the new claim map")
    results, staged, paths = {}, {}, {}
    while len(results) != len(groups):
        ready = [m for m in order if m not in results and all(d in results for d in deps[m])]
        requests, details = [], {}
        for m in ready[:64]:
            blocked = [d for d in deps[m] if d not in paths]
            if any(d not in staged for d in deps[m]):
                results[m] = dict(ok=False, blocked_by=blocked)
                continue
            source, lines, local = draft(groups[m], [*imports, *deps[m]], declarations, hints)
            direct = plan(deps, deps[m])[0]
            bodies = {str(line): proofs[claim] for line, claim in lines.items() if claim in proofs}
            requests.append(dict(op="solve", modules=[m], text=source, limit=len(lines),
                                 drafts={d: staged[d] for d in direct}, donor=donor, plan=bodies or None,
                                 axioms=[r["declaration"] for r in groups[m]], split=True, hints=local))
            details[m] = source, lines, blocked
        if not requests:
            continue
        reply = send(dict(op="batch", requests=requests))
        if len(reply.get("results", [])) != len(requests):
            raise ValueError(reply.get("output", "Incomplete response from the project service"))
        for m, row in zip(details, reply["results"]):
            source, lines, blocked = details[m]
            if row.get("mode") != "solve":
                results[m] = dict(ok=False, output=row["output"])
                continue
            if row["source_sha256"] != digest(source):
                raise ValueError(f"Unexpected draft source for {m}")
            solved = set()
            for edit in row["edits"]:
                line = edit["line"]
                if "candidate" in edit:
                    # Whole proof edits start at the preceding ':= by'.
                    if (line + 1 not in lines or edit["original"] != "by\n  sorry"
                            or edit["column"] != len(source.split("\n")[line-1])-1):
                        raise ValueError(f"Invalid whole proof for {m}")
                    line += 1
                elif line not in lines or edit["column"] != 3 or edit["original"] != "sorry":
                    raise ValueError(f"Invalid edit to claim statement in {m}")
                solved.add(line)
            text = rewrite(source, row["edits"])
            ok = (not blocked and row["ok"] and row["scope"] == "full_preflight"
                  and row["remaining"] == 0 and solved == set(lines))
            pending = [dict(p, claim=lines.get(p["line"])) for p in row["pending"]]
            rejected = [dict(p, claim=lines.get(p["line"]+1)) for p in row["rejected"]]
            outlines = [dict(p, claim=lines[int(p["plan"])]) for p in row["outlines"]]
            results[m] = dict(ok=ok, source=text, pending=pending, attempts=row["attempts"],
                              transferred=row.get("transferred", 0), blocked_by=blocked,
                              facts=row["facts"], rejected=rejected, planned=row["planned"], outlines=outlines,
                              reused_bodies=row["reused_bodies"],
                              proposed=[lines[n] for n in sorted(solved)],
                              reused_sites=row["reused_sites"], output=row["output"])
            if row["sites"] == len(lines):
                staged[m] = text
            if ok:
                paths[m] = Path(row["path"])
    return results, paths


def write_new(results, paths):
    if set(paths) != set(results) or not all(r["ok"] for r in results.values()):
        raise ValueError("Only a complete preflight can be saved")
    for m, path in paths.items():
        suffix = Path(m.replace(".", "/") + ".lean")
        if (not path.resolve().is_relative_to(Path.cwd().resolve()) or
                not path.match(str(suffix)) or path.exists() or path.is_symlink()):
            raise ValueError(f"Draft only creates new local modules: {path}")
    for m, path in paths.items():
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("x", encoding="utf-8", newline="\n") as f:
            f.write(results[m]["source"])


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("map", type=Path)
    cli.add_argument("--import", action="append", type=name, dest="imports", default=[])
    cli.add_argument("--hint", nargs=2, action="append", default=[], metavar=("CLAIM_ID", "TACTIC"))
    cli.add_argument("--plan", type=Path, help="JSON object mapping claim IDs to complete proof bodies")
    cli.add_argument("--outline", type=Path, help="Use a source-bound outline for proof search")
    cli.add_argument("--paper", type=Path, help="Attach source proofs by claim ID or by Lean name")
    cli.add_argument("--from", dest="donor", type=Path, help="Trusted older Lean source file or tree")
    cli.add_argument("--write", action="store_true", help="Create new modules after all preflights pass")
    args = cli.parse_args(argv)
    hints = defaultdict(list)
    for claim, tactic in args.hint:
        hints[claim].append(tactic)
    start = time.perf_counter()
    claims = load_claims(args.map)
    if args.outline:
        import outline
        paper = args.map.parent / json.loads(args.map.read_text("utf-8-sig"))["paper"].strip()
        for key, suggestions in outline.hints(args.outline, paper, claims, args.imports).items():
            room = 13 - len(hints[key])
            hints[key].extend(suggestions[:max(room, 0)])
    passages = Passages(args.paper) if args.paper else None
    if passages and passages.source.resolve() != (
            args.map.parent / json.loads(args.map.read_text("utf-8-sig"))["paper"].strip()).resolve():
        raise ValueError("The index must refer to the same paper as the claim map")
    results, paths = generate(claims, args.imports, hints,
                              proofs=json.loads(args.plan.read_text("utf-8-sig")) if args.plan else None,
                              donor=str(args.donor.resolve()) if args.donor else None)
    ok = all(r["ok"] for r in results.values())
    if passages:
        decls = {r["id"]: r["declaration"] for r in claims}
        for mod, result in results.items():
            for item in result.get("pending", []):
                passages.attach(item, mod, decls.get(item["claim"]), claim=item["claim"])
    if args.write and ok:
        write_new(results, paths)
    print(json.dumps(dict(ok=ok, scope="draft_preflight", modules=results,
                          written=ok and args.write, seconds=round(time.perf_counter() - start, 3),
                          **({"paper": passages.packet()} if passages else {})),
                     ensure_ascii=False))
    return int(not ok)
