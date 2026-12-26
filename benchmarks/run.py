"""Compare the same distinct edits with fresh Lean processes and a single worker."""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess as sp
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_batch import Batch, Worker, once, report


def measure(count):
    sp.run(["lake", "env", "lean", "--version"], check=True)
    cmd = ["lake", "env", "lean"]
    worker = Worker(cmd)
    target = Path("Triangle/Main.lean")
    base = target.read_text(encoding="utf-8")
    decls = ["Triangle.closedForm"]
    data = {"fresh": [], "worker": []}
    try:
        for i in range(1, count + 1):
            target.write_text(base + f"\nexample : ({i} : Nat) + 0 = {i} := rfl\n", encoding="utf-8")
            order = ["fresh", "worker"] if i % 2 else ["worker", "fresh"]
            for mode in order:
                start = time.perf_counter()
                batch = Batch(Path("."), Path(".lake/build/lib/lean"), ["Triangle.Main"])
                body, mapping = batch.render(decls)
                result = once(cmd, body) if mode == "fresh" else worker.check(batch, body)
                if report(*result, decls, mapping) or not batch.unchanged():
                    raise RuntimeError("Discarding a failed or stale run")
                data[mode].append(round(time.perf_counter() - start, 6))
    finally:
        worker.close()
    return {
        "platform": platform.system(), "arch": platform.machine(),
        "python": platform.python_version(),
        "lean": sp.check_output(["lean", "--version"], text=True).strip(),
        "edits": count, "seconds": data,
        "total_seconds": {k: round(sum(v), 6) for k, v in data.items()},
        "median_after_first_seconds": {
            k: round(statistics.median(v[1:]), 6) for k, v in data.items()
        },
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--edits", type=int, default=8)
    p.add_argument("--output", type=Path, help="new JSON file")
    args = p.parse_args()
    if args.edits < 2:
        p.error("At least two edits are required")
    cwd = Path.cwd()
    with tempfile.TemporaryDirectory(prefix="leansprint bench ") as tmp:
        shutil.copytree(ROOT / "examples", tmp, dirs_exist_ok=True,
                        ignore=shutil.ignore_patterns(".lake", "lake-manifest.json"))
        try:
            os.chdir(tmp)
            result = measure(args.edits)
        finally:
            os.chdir(cwd)
    raw = json.dumps(result, indent=2, ensure_ascii=False)
    print(raw)
    if args.output:
        with args.output.open("x", encoding="utf-8", newline="\n") as f:
            f.write(raw + "\n")


if __name__ == "__main__":
    main()
