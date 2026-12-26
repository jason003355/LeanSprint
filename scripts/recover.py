"""Isolate broken theorem proofs in a new draft tree using Lean's real command ranges."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import threading
import time

from from_cache import active, paths
import graph
import port
import sweep


def separate(text, spans):
    """Offsets from Lean are UTF-8 bytes. Report new draft lines for the proof plans."""
    raw = text.encode()
    draft = bytearray()
    plans, errors = {}, []
    cursor, line = 0, 1
    for a, (b, error) in spans:
        if not cursor <= a < b <= len(raw):
            raise ValueError("Unexpected proof boundaries from Lean")
        draft += raw[cursor:a]
        line += raw.count(b"\n", cursor, a)
        body = raw[a:b].decode()
        if str(line) in plans or not body.strip() or len(body) > 32768:
            raise ValueError(f"Expected a distinct proof of at most 32768 characters on draft line {line}")
        plans[str(line)] = body
        errors.append(dict(line=line, original_line=raw.count(b"\n", 0, a)+1, error=error))
        draft += b"by sorry"
        cursor = b
    draft += raw[cursor:]
    return draft.decode(), plans, errors


class Recovery:
    """The graph can read checked dependencies but never publish a provisional module."""
    inspect_all = True
    prior = None
    live = None

    def __init__(self, driver, plans):
        self.driver = driver
        self.plans = plans
        self.lock = threading.Lock()
        self.drafts = {}
        self.failures = {}

    def __call__(self, module, flags, lib, env, imports):
        relative = port.path(module)
        text = relative.read_text("utf-8-sig")
        out = (lib / relative).with_suffix(".olean")
        opts = [flag.removeprefix("-D").split("=", 1) for flag in flags]
        request = dict(source=text, moduleName=module, output=str(out), options=opts)
        helper = Path(__file__).with_name("Recover.lean")
        proc = subprocess.run([self.driver, "-j4", "-DwarningAsError=true", "--run", helper],
                              input=json.dumps(request) + "\n", env=env, capture_output=True,
                              encoding="utf-8", errors="replace", timeout=900)
        records = [line[8:] for line in proc.stdout.splitlines() if line.startswith("RECOVER ")]
        if proc.returncode or len(records) != 1:
            raise ValueError(f"{module} needs manual inspection\n" + (proc.stdout + proc.stderr)[-2400:])
        result = json.loads(records[0])
        if result["spans"]:
            draft, plan, errors = separate(text, result["spans"])
            sweep.write(self.plans / relative.with_suffix(".plan.json"), plan)
            with self.lock:
                self.drafts[relative] = draft
                self.failures[module] = errors
        return result["holes"]


def run(targets, cache, out, *, jobs=3, portable=False):
    start = time.perf_counter()
    project = Path.cwd()
    cache, out = cache.resolve(), out.resolve()
    port.validate_options(project, targets, cache, out, None, None, jobs, 8000)
    lean, dirs = paths(project, cache)
    driver = lean if portable else graph.private_driver(lean, dirs, cache)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent, prefix="leansprint-recover-") as tmp:
        draft = Path(tmp) / "result"
        draft.mkdir()
        recovery = Recovery(driver, draft / "attempts")
        lib = Path(tmp) / "imports"
        holes = {}
        build = graph.build(project, driver, dirs, targets, jobs=jobs, dest=lib, stage=recovery,
                            cache=None if portable else cache, drafts=holes)
        record = json.loads((lib / "inputs.json").read_text("utf-8"))
        counts = dict(scope="recovery_draft", modules=build["modules"], reused=build["reused"],
                      affected_files=len(recovery.drafts), isolated=sum(map(len, recovery.failures.values())),
                      open_modules=len(holes), seconds=round(time.perf_counter()-start, 3))
        if recovery.drafts:
            port.assemble(project, draft / "draft", record, recovery.drafts)
            sweep.write(draft / "recovery.json", dict(counts, failures=recovery.failures))
            if not active(project, lib, provisional=True):
                raise ValueError("Inputs changed during recovery")
            draft.rename(out)
        return counts


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("targets", nargs="+")
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--out", type=Path, required=True, help="Fresh directory for draft and attempts")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--portable", action="store_true", help="Use the upstream compiler for discovery")
    data = run(**vars(cli.parse_args(argv)))
    print(json.dumps(data))
    return 0
