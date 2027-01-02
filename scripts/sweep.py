"""Collect reusable proof plans and open goals across a draft tree, without editing sources."""
from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys
import time

from batch import name
from engine import call
from solve import digest, rewrite
from transfer import sources


def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8", newline="\n") as f:
        json.dump(value, f, ensure_ascii=False, indent=2)
        f.write("\n")


def body_plan(answer):
    plans, steps = {}, []
    for edit in answer["edits"]:
        if "candidate" in edit:
            term = edit["tactic"]
        elif "body" in edit:
            term = edit["body"]
        else:
            steps.append(edit)
            continue
        line = str(edit["line"])
        if line in plans:
            raise ValueError(f"Ambiguous proof line {line}")
        plans[line] = term
    return plans, steps


def export(directory, relative, request, answer):
    """Only whole declarations checked by Lean are reusable as proof plans."""
    module = request["modules"][0]
    output = directory / relative
    tag = digest(request["text"])
    summary = dict(module=module, source_sha256=tag, complete=False, bodies=0,
                   steps=0, transferred=0, remaining=0, errors=0, attempts=0)
    if answer.get("mode") != "solve" or answer.get("source_sha256") != tag:
        summary.update(errors=1, error=answer.get("output") or "Draft fingerprint mismatch")
        return summary
    plans, steps = body_plan(answer)
    expected = "provisional_module" if "trial_source" in request else "full_preflight"
    complete = answer["ok"] and answer["scope"] == expected and answer["remaining"] == 0
    summary.update(complete=complete, remaining=answer["remaining"], steps=len(steps),
                   corrected=sum("corrected" in e.get("candidate", {}) for e in answer["edits"]),
                   skipped=answer["skipped"], positions=len(answer["pending"]),
                   jointly_checked=answer.get("jointly_checked", 0),
                   attempts=answer["attempts"], bodies=len(plans), transferred=answer["transferred"],
                   errors=int(not complete and not answer["remaining"]))
    origins = [dict(line=e["line"], column=e["column"], donor=e["candidate"]) for e in answer["edits"]
               if "file" in e.get("candidate", {})]
    if origins:
        summary["origins"] = origins
    write(output.with_suffix(".plan.json"), plans)
    if complete:
        # Recover the preflighted text for an early upstream build without
        # reparsing proof boundaries or keeping another copy of every proof.
        summary["placements"] = [
            [e["line"], e["column"], e["original"], len(e.get("body", e["tactic"])) - len(e["tactic"])]
            for e in answer["edits"] if "candidate" in e or "body" in e]
        summary["result_sha256"] = digest(rewrite(request["text"], answer["edits"]))
    if steps or not complete:
        fields = ("pending", "facts", "rejected", "outlines", "skipped", "output")
        write(output.with_suffix(".goals.json"),
              dict(summary, step_edits=steps, **{k: answer[k] for k in fields}))
    return summary


def plan_directories(plans):
    folders = [] if plans is None else [plans] if isinstance(plans, Path) else plans
    if not all(f.is_dir() for f in folders):
        raise ValueError("Supply the directories containing reviewed module plans")
    return folders


def combined_plan(folders, relative):
    """Independent authors may offer different proofs of the same statement."""
    choices = {}
    for folder in folders:
        path = (folder / relative).with_suffix(".plan.json")
        if not path.is_file():
            continue
        plans = json.loads(path.read_text("utf-8-sig"))
        if not isinstance(plans, dict):
            raise ValueError(f"Expected a proof plan object in {path}")
        for line, proposed in plans.items():
            terms = [proposed] if isinstance(proposed, str) else proposed
            if not isinstance(terms, list) or not terms or not all(isinstance(t, str) for t in terms):
                raise ValueError(f"Missing proof terms at {path}:{line}")
            items = list(dict.fromkeys([*choices.get(line, []), *terms]))
            if len(items) > 16:
                raise ValueError(f"More than 16 alternatives at {path}:{line}")
            choices[line] = items
    return {line: terms[0] if len(terms) == 1 else terms for line, terms in choices.items()}


def request(module, relative, text, folders, donor, split, budget, fix=False):
    q = dict(op="solve", modules=[module], text=text, split=split, fix=fix, limit="all", budget=budget)
    if donor:
        q["donor"] = str(donor.resolve())
    if choices := combined_plan(folders, relative):
        q["plan"] = choices
    return q


def summarize(entries, start, staged):
    totals = Counter()
    for row in entries:
        totals.update({k: int(v) for k, v in row.items() if isinstance(v, int)})
    imports = "saved_project" if staged is None else "provisional_declarations"
    summary = dict(scope="individual_drafts", imports=imports, files=len(entries),
                   seconds=round(time.perf_counter()-start, 3), **totals)
    summary["ok"] = staged is None and totals["complete"] == len(entries)
    return summary


def run(tree, out, *, donor=None, plans=None, split=False, fix=False, send=call, width=64,
        budget=8000, staged=None):
    """Each draft has the saved project's dependencies. Other drafts are never implicit imports."""
    if not tree.is_dir():
        raise ValueError("Give a tree with paths relative to the project source root")
    folders = plan_directories(plans)
    if type(budget) is not int or not 1 <= budget <= 200000:
        raise ValueError("Use 1 to 200000 Lean heartbeats per trial")
    start = time.perf_counter()
    entries, pending = [], []
    totals = Counter()
    seen = set()

    def flush():
        if not pending:
            return
        # Launch likely long searches first, preserving source order in the report.
        def cost(item):
            text = item[1]["text"]
            return text.count("sorry") + text.count("admit"), len(text)
        order = sorted(range(len(pending)), key=lambda i: cost(pending[i]), reverse=True)
        reply = send(dict(op="batch", requests=[pending[i][1] for i in order]))
        if len(reply.get("results", [])) != len(pending):
            raise ValueError(reply.get("output", "Incomplete batch response"))
        answers = dict(zip(order, reply["results"]))
        for i, (relative, q) in enumerate(pending):
            answer = answers[i]
            row = export(out, relative, q, answer)
            if staged is not None and row["complete"]:
                staged[relative] = rewrite(q["text"], answer["edits"])
            entries.append(row)
            totals.update({k: v for k, v in row.items() if isinstance(v, int)})
        print(f"{len(entries)} drafts, {totals['bodies']} candidate proofs, "
              f"{totals['remaining']} open goals", file=sys.stderr, flush=True)
        pending.clear()

    paths = sources(tree) if staged is None else (tree / p for p in staged)
    for path in paths:
        text = path.read_text("utf-8-sig")
        if staged is None and not re.search(r"\b(?:sorry|admit)\b", text):
            continue
        relative = path.relative_to(tree)
        module = name(".".join(relative.with_suffix("").parts))
        if relative != Path(*module.split(".")).with_suffix(".lean") or module in seen:
            raise ValueError(f"Use unambiguous module paths, got {relative}")
        if not seen:
            out.mkdir(parents=True, exist_ok=False)
        seen.add(module)
        q = request(module, relative, text, folders, donor, split, budget, fix)
        pending.append((relative, q))
        if len(pending) == width:
            flush()
    flush()
    if not entries:
        raise ValueError("No Lean draft files containing sorry or admit")
    summary = summarize(entries, start, staged)
    write(out / "summary.json", dict(summary, modules=entries))
    return summary


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("tree", type=Path, help="Lean drafts arranged by module path")
    cli.add_argument("--out", type=Path, required=True, help="New directory for plans and open goals")
    cli.add_argument("--from", dest="donor", type=Path, help="Trusted older Lean file or tree")
    cli.add_argument("--plans", type=Path, action="append", help="A plan directory. Repeat in preference order.")
    cli.add_argument("--split", action="store_true")
    cli.add_argument("--fix", action="store_true")
    cli.add_argument("--budget", type=int, default=8000, help="Lean heartbeats per speculative trial")
    report = run(**vars(cli.parse_args(argv)))
    print(json.dumps(report, ensure_ascii=False))
    return int(not report["ok"])
