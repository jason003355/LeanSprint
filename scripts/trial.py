"""Check a group of proof edits against a live draft graph, even during its first scan."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
import json
from pathlib import Path
import secrets
import sys
from tempfile import TemporaryDirectory
import time

from batch import name
import brief
from engine import call
import revise
import sweep


@contextmanager
def register(owner, pool):
    """Retire this generation before stopping its workers and removing their imports."""
    token = secrets.token_hex(16)
    with owner.lock:
        owner.live[token] = pool
    try:
        yield token
    finally:
        with owner.lock:
            del owner.live[token]


def submit(live, args):
    """Only the exact drafts announced by this service can use provisional imports."""
    pool = live.get(args.get("live"))
    if pool is None:
        raise ValueError("Draft session ended. Use the latest live port report.")
    batch = []
    with pool.lock:
        for mod, payload in args["proofs"].items():
            digest = pool.ready.get(name(mod))
            if not digest or digest != payload["source"]:
                raise ValueError(f"Use an announced draft from this session for {mod}")
            split = bool(args.get("split") or args.get("fix"))
            batch.append(dict(op="solve", modules=[mod], plan=payload["plan"], trial_source=digest,
                              limit="all", budget=args["budget"], only=not split, split=split,
                              fix=bool(args.get("fix"))))
    return pool.submit(dict(op="batch", requests=batch))


def generation(results):
    if (results / "port.json").exists():
        return brief.read(results / "port.json").get("live")
    if (results / "stream.jsonl").exists():
        return brief.progress(results)[1].get("live")
    return brief.read(results / "summary.json").get("live")


def keep_failures(answer, prior):
    """Preserve unedited failed transplants for the next targeted correction."""
    open_lines = {p["line"] for p in answer["pending"]}
    def site(r):
        return r.get("site", r["line"])
    open_lines.difference_update(site(r) for r in answer["rejected"])
    for attempt in prior["rejected"]:
        if site(attempt) in open_lines:
            answer["rejected"].append(attempt)
            who = attempt.get("candidate", {})
            if isinstance(who, dict) and "plan" in who:
                answer["outlines"].extend(o for o in prior["outlines"] if o["plan"] == who["plan"])


def run(results, edits, out, *, split=False, fix=False, budget=8000, send=call):
    start = time.perf_counter()
    if out.exists():
        raise FileExistsError("Choose a fresh trial directory")
    session = generation(results)
    if not session:
        raise ValueError("Start a service and run port there before trial")
    changes, _ = revise.propose(results, edits, Path.cwd())
    if len(changes) > 64:
        raise ValueError("Use at most 64 modules per trial")
    proofs, drafts = {}, {}
    for rel, new in changes.items():
        module = name(".".join(rel.parts))
        prior = brief.read(results / rel.with_suffix(".goals.json"))
        text = rel.with_suffix(".lean").read_text("utf-8-sig")
        if sweep.digest(text) != prior["source_sha256"]:
            raise ValueError(f"Draft changed for {module}")
        plan = {**sweep.combined_plan([results], rel), **new}
        proofs[module] = dict(source=prior["source_sha256"], plan=plan)
        drafts[rel] = prior, dict(modules=[module], text=text, trial_source=prior["source_sha256"])
    reply = send(dict(op="trial", live=session, proofs=proofs, split=split, fix=fix, budget=budget))
    if len(reply.get("results", [])) != len(proofs):
        raise ValueError(reply.get("output", "Incomplete trial response"))
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as temp:
        dest = Path(temp) / "trial"
        rows = []
        for (rel, (prior, request)), answer in zip(drafts.items(), reply["results"], strict=True):
            if answer.get("mode") != "solve":
                raise ValueError(answer.get("output", "Failed draft check"))
            keep_failures(answer, prior)
            row = sweep.export(dest, rel, request, answer)
            if row["errors"]:
                raise ValueError(row.get("error") or answer.get("output") or "Failed module preflight")
            rows.append(row)
        result = sweep.summarize(rows, start, staged=True)
        result.update(scope="provisional_trial", ok=all(r["complete"] for r in rows),
                      submitted=sum(map(len, changes.values())), live=session)
        sweep.write(dest / "summary.json", dict(result, modules=rows))
        dest.rename(out)
    return result


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("results", type=Path, help="Live port report or prior trial from the same active session")
    cli.add_argument("--edits", type=Path, help="JSON edits by module and proof line, default stdin")
    cli.add_argument("--out", required=True, type=Path, help="New directory for verified proposals and open goals")
    cli.add_argument("--budget", type=int, default=8000)
    cli.add_argument("--split", action="store_true", help="Also search remaining steps in outlines and drafts")
    cli.add_argument("--fix", action="store_true", help="Also try repairing failed final tactics")
    args = cli.parse_args(argv)
    args.edits = brief.read(args.edits) if args.edits else json.load(sys.stdin)
    result = run(**vars(args))
    print(json.dumps(result, ensure_ascii=False))
    return int(not result["ok"])
