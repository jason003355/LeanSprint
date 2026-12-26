"""Read a bounded set of open Lean goals, ranked by the work they unblock."""
from __future__ import annotations

import argparse
from collections import defaultdict
import json
from pathlib import Path
import re

from batch import name
from paper import Passages
import premises
from solve import digest


def read(path):
    return json.loads(path.read_text("utf-8-sig"))


def order(status, rows):
    """Topological waves of unfinished modules. Prefer the largest downstream reach."""
    parents = status.get("blocked_by", {})
    children = defaultdict(set)
    for m, waits in parents.items():
        for n in waits:
            children[n].add(m)
    ranks = {n: i for i, n in enumerate(status.get("ready", []))}
    pending = set(rows)
    waves = []
    while pending:
        ready = sorted(n for n in pending if pending.isdisjoint(parents.get(n, [])))
        if not ready:
            raise ValueError("Cyclic draft report")
        waves.append(ready)
        pending.difference_update(ready)
    reach = {}
    for wave in reversed(waves):
        for n in wave:
            reach[n] = set(children[n])
            for child in children[n]:
                reach[n].update(reach.get(child, ()))
    for wave in waves:
        for n in sorted(wave, key=lambda n: (-len(reach[n]), ranks.get(n, len(ranks)), n)):
            yield n, len(reach[n])


def shared_context(goals):
    """Factor out only complete, identical lines of the local context."""
    prefix = []
    for line in goals[0].splitlines(keepends=True):
        if "⊢" in line or not line.endswith("\n"):
            break
        prefix.append(line)
    for goal in goals[1:]:
        while prefix and not goal.startswith("".join(prefix)):
            prefix.pop()
    return "".join(prefix) if len(goals) > 1 else ""


def progress(results):
    """Only consume complete records whose goal and plan files have been closed."""
    stream = (results / "stream.jsonl").read_bytes()
    modules, ready, blocked = [], [], {}
    for line in stream.splitlines(keepends=True):
        if not line.endswith(b"\n"):
            break
        event = json.loads(line)
        row = event["entry"]
        modules.append(row)
        if not row["complete"]:
            if event["waiting_on"]:
                blocked[row["module"]] = event["waiting_on"]
            else:
                ready.append(row["module"])
    if not modules:
        raise ValueError("Waiting for the first checked draft")
    return (dict(imports="provisional_declarations", modules=modules,
                 errors=sum(m["errors"] for m in modules)),
            dict(ready=ready, blocked_by=blocked, live=event.get("live")))


def previous_attempt(attempt, outlines):
    detail = dict(body=attempt["body"], error=attempt["errors"][0])
    pos = re.search(r"<stdin>:(\d+):(\d+):", detail["error"])
    if pos:
        offset = int(pos[1]) - attempt["start"]
        if 0 <= offset <= detail["body"].count("\n"):
            detail["body_line"] = offset + 1
    candidate = attempt.get("candidate", {})
    if isinstance(candidate, dict) and "plan" in candidate:
        for o in outlines:
            if (o["plan"], o["choice"]) != (candidate["plan"], candidate["choice"]):
                continue
            if o["pending"] and o.get("draft") == detail["body"]:
                detail["open_steps"] = len(o["pending"])
                detail["subgoals"] = [dict(body_line=p["line"], goal=p["goal"]) for p in o["pending"][:3]]
            break
    return detail


def packet(results, *, tree=None, module=None, offset=0, limit=8, facts=8, attempts=False, paper=None, source=False):
    if isinstance(paper, Path):
        paper = Passages(paper)
    if offset < 0 or limit < 1 or facts < 0:
        raise ValueError("Supply a positive goal count and nonnegative offset and fact count")
    port = results / "port.json"
    partial = not port.exists() and (results / "stream.jsonl").is_file()
    if partial:
        report, status = progress(results)
    else:
        report = read(results / "summary.json")
        status = read(port) if port.exists() else {}
        partial = bool(status.get("declaration_errors"))
        if (report.get("imports") == "provisional_declarations" and not status
                and report.get("scope") != "provisional_trial"):
            raise ValueError("Wait for port to finish and write port.json")
    rows = {name(r["module"]): r for r in report["modules"] if not r["complete"]}
    if module is not None and module not in rows:
        raise ValueError("Select an unfinished module in the report")
    available, modules, index, evidence = 0, [], {}, []
    local = source or paper is not None or tree is not None or report.get("imports") == "provisional_declarations"
    allowance = 40000
    sources = premises.Sources(tree or Path.cwd(), Path.cwd()) if local else None
    for n, reach in order(status, rows):
        if module is not None and n != module:
            continue
        base = Path(*n.split("."))
        path = results / base.with_suffix(".goals.json")
        row = rows[n]
        if row["errors"]:
            raise ValueError(f"Inspect the failed request for {n}: {row.get('error', 'see goals file')}")
        if "positions" in row and (available >= offset+limit or available+row["positions"] <= offset):
            available += row["positions"]
            continue
        if not path.exists():
            raise ValueError(f"Inspect the failed request for {n}: {row.get('error', 'missing report')}")
        data = read(path)
        if data["source_sha256"] != row["source_sha256"] or data["module"] != n:
            raise ValueError(f"Inconsistent reports for {n}")
        todo = data["pending"]
        if len(todo) != row.get("positions", len(todo)):
            raise ValueError(f"Inconsistent open goal count for {n}")
        subset = todo[max(0, offset-available):max(0, offset+limit-available)]
        available += len(todo)
        if not subset:
            continue
        if local:
            path = (tree or Path.cwd()) / base.with_suffix(".lean")
            code = path.read_text("utf-8-sig")
            if digest(code) != row["source_sha256"]:
                raise ValueError(f"Draft changed for {n}. Refresh the report.")
        context = shared_context([r["goal"] for r in subset])
        headings = []
        if paper:
            sources.read(n)
            headings = list(premises.headings(sources.code[n]))
        goals = []
        for r in subset:
            refs = []
            choices = (sources.combine(n, r, data["facts"], facts) if sources and facts
                       else [data["facts"][k] for k in r.get("facts", [])[:facts]])
            for item in choices:
                key = item["name"], item["signature"], item.get("module"), item.get("line")
                if key not in index:
                    index[key] = len(evidence)
                    evidence.append(item)
                refs.append(index[key])
            entry = dict(line=r["line"], column=r["column"], goal=r["goal"][len(context):], facts=refs)
            if sources and facts and (current := sources.locate(n, r["line"])):
                entry["theorem"] = current.name
            if paper:
                decl = next((d for _, start, d, _, end in headings if start <= r["line"] <= end), None)
                if decl:
                    entry["theorem"] = decl
                paper.attach(entry, n, decl)
            step = r.get("refinement")
            if step and step["goals"] != [r["goal"].split("⊢ ")[-1]]:
                entry["suggested_step"] = step["tactic"]
            for attempt in data["rejected"]:
                if attempt.get("site", attempt["line"]) == r["line"] and attempt.get("errors"):
                    if attempts and "body" in attempt:
                        detail = previous_attempt(attempt, data.get("outlines", []))
                        if sources and facts:
                            hints = premises.evidence(sources, n, r["line"], detail["body"], detail)
                            if hints:
                                detail["references"] = hints
                        entry["attempt"] = detail
                    else:
                        entry["last_error"] = attempt["errors"][0].split("\n\n")[0][:240]
                    break
            goals.append(entry)
        group = dict(module=n, plan=base.with_suffix(".plan.json").as_posix(), goals=goals)
        if source:
            # Include the declaration neighborhoods first when a file exceeds the budget.
            numbered = code.splitlines()
            count = min(allowance, 16000)
            blocks = []
            if len(code) <= count:
                blocks.append((1, code))
            else:
                stop = 0
                for item in subset:
                    start = max(stop, item["line"]-16, 0)
                    stop = min(len(numbered), item["line"]+1)
                    if start >= stop or not count:
                        continue
                    portion = "\n".join(numbered[start:stop])[-count:]
                    blocks.append((stop-portion.count("\n"), portion))
                    count -= len(portion)
                group["source_truncated"] = True
            group["source"] = [dict(line=k, text=text) for k, text in blocks]
            allowance -= sum(len(text) for _, text in blocks)
        if paper:
            paper.suggest(group)
        if context:
            group["shared_context"] = context
        if status:
            group.update(waiting_on=status["blocked_by"].get(n, []), downstream=reach)
        modules.append(group)
    return dict(scope=report["imports"], partial=partial, processed=len(report["modules"]),
                open_positions=available, offset=offset,
                next_offset=offset+limit if offset+limit < available else None, modules=modules,
                facts=evidence,
                skipped=sum(r.get("skipped", 0) for r in report["modules"]),
                errors=report["errors"], **({"paper": paper.packet()} if paper else {}),
                **({"declaration_errors": status["declaration_errors"], "deferred": status["deferred"]}
                   if status.get("declaration_errors") else {}))


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("results", type=Path, help="Directory written by port or sweep")
    cli.add_argument("--tree", type=Path, help="Check the draft fingerprints against this directory")
    cli.add_argument("--paper", type=Path, help="Local source proof index made by paper")
    cli.add_argument("--source", action="store_true", help="Include draft excerpts with original line numbers")
    cli.add_argument("--module", help="Restrict to one unfinished module")
    cli.add_argument("--offset", type=int, default=0)
    cli.add_argument("--limit", type=int, default=8)
    cli.add_argument("--facts", type=int, default=8, help="Maximum signatures per open position")
    cli.add_argument("--attempts", action="store_true", help="Include rejected proofs and their first diagnostics")
    print(json.dumps(packet(**vars(cli.parse_args(argv))), ensure_ascii=False, separators=(",", ":")))
    return 0
