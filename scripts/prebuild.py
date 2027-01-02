"""Run upstream Lean on finished branches while proofs in other branches are still open."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import sqlite3
import sys
from tempfile import TemporaryDirectory
import time

import brief
from from_cache import paths
import graph
import port
from premises import without_comments
from solve import digest, rewrite


def completed(reports):
    """First checked result for a module wins. Ignore incomplete stream lines."""
    found = {}
    for folder in reports:
        if (folder / "summary.json").is_file():
            report = brief.read(folder / "summary.json")
        else:
            report, _ = brief.progress(folder)
        for row in report["modules"]:
            if row["complete"] and not row["errors"] and not row.get("skipped"):
                found.setdefault(row["module"], (folder, row))
    return found


def render(text, folder, row):
    rel = port.path(row["module"])
    plan = brief.read(folder / rel.with_suffix(".plan.json"))
    goals = brief.read(folder / rel.with_suffix(".goals.json")) if row["steps"] else None
    return apply_plan(text, row, plan, goals)


def apply_plan(text, row, plan, goals):
    module = row["module"]
    if row["source_sha256"] != digest(text) or "placements" not in row:
        raise ValueError(f"Refresh the draft report for {module}")
    edits = []
    for line, column, original, offset in row["placements"]:
        term = plan.get(str(line))
        if not isinstance(term, str) or offset not in (0, 3):
            raise ValueError(f"Invalid preflighted plan for {module}")
        edits.append(dict(line=line, column=column, original=original, tactic=term[offset:]))
    if row["steps"]:
        edits.extend(goals["step_edits"])
    result = rewrite(text, sorted(edits, key=lambda e: (e["line"], e["column"])))
    if digest(result) != row["result_sha256"]:
        raise ValueError(f"Changed proof plan for {module}")
    return result


def available(order, imports, pending):
    ready = set()
    for mod in order:
        if mod not in pending and ready.issuperset(imports[mod]):
            ready.add(mod)
    return ready


def warm(roots, imports, staged, project, lean, dirs, jobs):
    closure = graph.plan(imports, roots)[0]
    inputs = {str(port.path(m)): None for m in closure}
    with TemporaryDirectory(prefix="leansprint-ready-") as tmp:
        work = Path(tmp) / "src"
        port.assemble(project, work, dict(inputs=inputs), staged)
        result = graph.build(work, lean, dirs, roots, jobs=jobs, dest=Path(tmp) / "strict")
        if result["compiled"] + result["reused"] != len(closure):
            raise ValueError("Ready module closure changed during the build")
        return result["compiled"], result["reused"]


class Follow:
    """Read each completed proof once. The upstream scheduler owns the dependency graph."""
    def __init__(self, folder, pending, idle):
        import work
        self.folder, self.pending, self.idle = folder, pending, idle
        self.live = work.report(folder)[1]["live"]
        self.seen = set()
        self.prebuilt = dict(modules=0, compiled=0)
        self.finished = 0
        self.deadline = time.monotonic() + idle

    def poll(self, reused, compiled):
        import work
        rows, status, partial = work.report(self.folder)
        if status["live"] != self.live or status.get("declaration_errors"):
            raise ValueError("The live scan changed or reported declaration errors")
        pending, incoming = self.pending, {}
        announced = (rows.keys() & pending.keys()) - self.seen
        for mod in announced:
            row = rows[mod]
            if (row["errors"] or row.get("skipped") or row["source_sha256"] != digest(pending[mod])
                    or not (row["complete"] or row.get("positions"))):
                raise ValueError(f"Missing or stale open proof report for {mod}")
            self.seen.add(mod)
            if row["complete"]:
                incoming[mod] = render(pending.pop(mod), self.folder, row)
        unknown = pending.keys() - self.seen
        if unknown and not partial:
            raise ValueError(f"Missing or stale open proof report for {sorted(unknown)[0]}")
        try:
            with work.transaction(self.folder, self.live) as db:
                answers = work.snapshot(db, pending.keys() & self.seen)
        except sqlite3.Error as e:
            raise ValueError(f"Shared work database: {e}") from e
        for mod, result in answers.items():
            row = result["row"]
            if not row["complete"]:
                continue
            if row["module"] != mod or row["errors"] or row["skipped"]:
                raise ValueError(f"Invalid submission for {mod}")
            incoming[mod] = apply_plan(pending.pop(mod), **result)
        done = not pending and not partial
        # Freeze the early count when the last proof arrives. The scan
        # can close later, after its own independent build.
        if pending or incoming:
            self.prebuilt = dict(modules=compiled + reused, compiled=compiled)
        if announced or incoming or self.finished != compiled + reused:
            self.deadline = time.monotonic() + self.idle
            if incoming and self.finished != compiled + reused:
                print(f"Upstream Lean checked {compiled + reused} modules, {len(pending)} awaiting proofs",
                      file=sys.stderr, flush=True)
            self.finished = compiled + reused
        elif not done and time.monotonic() >= self.deadline:
            raise ValueError(f"Waiting for the scan or proofs timed out. Open modules: {list(pending)[:8]}")
        return incoming, done


def run(targets, cache, reports=(), jobs=1, *, out=None, replay=False, trim=None,
        follow=None, idle=None):
    if jobs < 1:
        raise ValueError("Use a positive job count")
    if follow is not None:
        if out is None or reports or replay or trim is not None:
            raise ValueError("Use finish --follow with one live scan and the ordinary upstream compiler")
        if idle is not None and idle < 1:
            raise ValueError("Use a positive idle timeout")
        if not (follow / "port.json").is_file() and not (follow / "stream.jsonl").is_file():
            raise ValueError("Wait for the first live draft report before using --follow")
    elif idle is not None:
        raise ValueError("Use --idle with --follow")
    start = time.perf_counter()
    project = Path.cwd()
    config = graph.config_hash(project)
    if out is not None:
        out = out.resolve()
        port.validate_options(project, targets, cache, out, None, None, jobs, 8000)
    elif replay or trim is not None:
        raise ValueError("Use finish to request kernel replay or trim imports")
    cache = cache.resolve()
    lean, dirs = paths(project, cache)
    env = dict(os.environ, LEAN_SYSROOT=str(dirs[0].parents[1]), LEAN_PATH=os.pathsep.join(map(str, dirs)))
    files, _, meta, imports, _ = graph.scan(project, graph.options(project), lean, env)
    order, children, _ = graph.plan(imports, targets)
    proposals = completed(reports)
    pending, staged = {}, {}
    for mod in order:
        text = files[mod].read_text("utf-8-sig")
        if mod in proposals:
            text = render(text, *proposals[mod])
        # An inexpensive conservative filter. The official compiler checks
        # each source again with warnings as errors in a separate library.
        if re.search(r"\b(?:sorry|admit)\b", without_comments(text)):
            pending[mod] = text
            continue
        if mod in proposals:
            staged[port.path(mod)] = text
    def unchanged():
        if config != graph.config_hash(project) or any(graph.stamp(files[m]) != meta[m] for m in order):
            raise ValueError("Sources changed during the build")

    live = Follow(follow, pending, idle or 1800) if follow is not None else None
    proposals_waiting = len(pending) if live else 0
    ready = available(order, imports, pending)
    if out is not None:
        if not live and len(ready) != len(order):
            pending = [m for m in order if m not in ready and ready.issuperset(imports[m])]
            raise ValueError(f"Open dependencies remain. Check these modules first: {pending[:8]}")
        # Every selected term still has to pass a strict build. Neither an
        # earlier speculative search nor a live service is needed for this step.
        out.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=out.parent, prefix="leansprint-finish-") as tmp:
            inputs = {str(port.path(m)): None for m in order}
            work = Path(tmp) / "project"
            port.assemble(project, work, dict(inputs=inputs), staged)
            unchanged()
            if trim is not None:
                from trim import narrow
                reduced = narrow(work, trim, ready, roots=targets)
            compiler = (graph.private_driver(lean, dirs, cache), cache) if replay else None
            audit = port.verify(work, Path(tmp) / "strict", lean, dirs, targets, jobs, replay=compiler, follow=live)
            unchanged()
            if audit["ok"]:
                work.rename(out)
        return dict(ok=audit["ok"], scope=audit["scope"], modules=len(order), proposed=len(staged) + proposals_waiting,
                    audit=audit, seconds=round(time.perf_counter()-start, 3),
                    **({"prebuilt": live.prebuilt} if live else {}),
                    **({"trim": reduced} if trim is not None else {}))

    roots = sorted(m for m in ready if ready.isdisjoint(children[m]))
    compiled, reused = warm(roots, imports, staged, project, lean, dirs, jobs) if roots else (0, 0)
    unchanged()
    return dict(ok=True, scope="official_ready", modules=len(ready), deferred=len(order)-len(ready),
                proposed=len(staged), compiled=compiled, reused=reused, seconds=round(time.perf_counter()-start, 3))


def main(argv, *, finish=False):
    cli = argparse.ArgumentParser(description="Assemble and verify completed proposals." if finish else __doc__)
    cli.add_argument("targets", nargs="+", help="Root modules of the whole project")
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--report", type=Path, action="append", default=[], dest="reports",
                     help="Checked port or trial output. Repeat in preference order.")
    cli.add_argument("--jobs", type=int, default=3 if finish else 1, help="Concurrent compiler processes")
    if finish:
        cli.add_argument("--out", type=Path, required=True, help="Fresh project directory for the checked sources")
        cli.add_argument("--follow", type=Path, metavar="SCAN",
                         help="Compile finished branches as live draft reports and submissions arrive")
        cli.add_argument("--idle", type=int, help="Seconds to wait for another completed module (default 1800)")
        cli.add_argument("--replay", action="store_true", help="Request kernel replay of a strict private build")
        cli.add_argument("--trim", nargs="*", metavar="MODULE",
                         help="Use a live service to narrow full Mathlib imports in all or selected legacy files")
    data = run(**vars(cli.parse_args(argv)))
    print(json.dumps(data))
    return int(not data["ok"])
