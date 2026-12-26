"""Alternate upstream and LeanSprint kernel replay on identical trusted .olean declarations."""
from contextlib import ExitStack
import argparse
import json
import os
from pathlib import Path
import shutil
from statistics import median
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import from_cache
import kernel
import native


def build(lean, work):
    root = native.prefix(lean)
    pack = kernel.active()
    if not pack:
        raise ValueError("Build the LeanSprint kernel before comparing its object files")
    shutil.copyfile(ROOT / "benchmarks/Replay.lean", work / "Replay.lean")
    leanc = root / "bin/leanc.exe"
    def run(*cmd):
        subprocess.run(cmd, cwd=work, check=True, timeout=300)
    run(lean, "-j4", "-DwarningAsError=true", "-c", "Replay.c", "Replay.lean")
    run(leanc, "-O2", "-c", "Replay.c", "-o", "Replay.o")
    for label, extra in (("official", []), ("visitors", [pack / "equality.o", pack / "visitors.o"])):
        run(leanc, "Replay.o", *extra, "-o", label + ".exe")


def replay(work, file, env, rounds):
    def read(process, token):
        line = process.stdout.readline().strip()
        if not line.startswith(token + " "):
            raise ValueError(f"{file.name} failed to replay: {line}")
        return [int(s) for s in line.split()[1:]]

    def close(process):
        process.stdin.close()
        try:
            process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()
        finally:
            process.stdout.close()
        if process.returncode:
            raise ValueError(f"Unexpected replay exit code {process.returncode}")

    def check(process, count):
        print(count, file=process.stdin, flush=True)
        return read(process, "checked")[0] / 1e6 / count

    with ExitStack() as pool:
        processes, series, sizes = {}, {}, set()
        for label in ("official", "visitors"):
            proc = subprocess.Popen([work / (label + ".exe"), file], cwd=work, env=env,
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True,
                                    stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
            pool.callback(close, proc)
            sizes.add(read(proc, "ready")[0])
            processes[label], series[label] = proc, []
        if len(sizes) != 1 or not min(sizes):
            raise ValueError("Expected identical nonempty declaration sets")
        warm = [check(p, 1) for p in processes.values()]
        count = min(250, max(1, int(410 / max(0.01, min(warm)))))
        for i in range(rounds):
            for label in reversed(processes) if i % 2 else processes:
                series[label].append(check(processes[label], count))
        return dict(declarations=sizes.pop(), repeats=count, milliseconds=series,
                    medians={k: median(v) for k, v in series.items()})


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("files", type=Path, nargs="+", help="Trusted official .olean files, with all parts")
    cli.add_argument("--cache", required=True, type=Path)
    cli.add_argument("--library", type=Path, help="Directory containing local imports")
    cli.add_argument("--rounds", default=8, type=int)
    args = cli.parse_args()
    if args.rounds < 2 or args.rounds % 2:
        cli.error("Use an even number of measured rounds >= 2")
    lean, dirs = from_cache.paths(Path.cwd(), args.cache.resolve())
    if args.library:
        dirs[1] = args.library.resolve()
    env = dict(os.environ, LEAN_SYSROOT=str(lean.parents[1]), LEAN_NUM_THREADS="4",
               LEAN_PATH=os.pathsep.join(map(str, dirs)))
    with TemporaryDirectory(prefix="leansprint-kernel-") as temp:
        work = Path(temp)
        build(lean, work)
        for file in args.files:
            result = replay(work, file.resolve(strict=True), env, args.rounds)
            print(json.dumps(dict(file=file.name, **result)), flush=True)


if __name__ == "__main__":
    main()
