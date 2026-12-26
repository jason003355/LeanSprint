"""Compare fresh per-compiler stores on a local trust boundary. Run in a Lake project."""
import argparse
import json
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import graph
import native
import tactics
from from_cache import paths


def compare(projects, cache, targets, folder, jobs, threads, fast_first=False):
    observations = []
    previous = Path.cwd()
    saved = os.environ.get("LEAN_PATH")
    try:
        for i, project in enumerate(projects):
            os.chdir(project)
            stock, dirs = paths(project, cache)
            root = native.prefix(stock)
            os.environ["LEAN_PATH"] = os.pathsep.join(map(str, dirs))
            extra = (tactics.location(cache) / "build.json").exists()
            fast = tactics.installed(root, cache, dirs[1], driver=True) if extra else native.compiler(root)
            builds = [("official", stock), ("accelerated", fast)]
            if fast_first:
                builds.reverse()
            data, manifests = {}, {}
            for label, exe in builds:
                dest = folder / f"{label}-{i}"
                result = graph.build(project, exe, dirs, targets, jobs=jobs, threads=threads,
                                     store_root=folder / label, dest=dest,
                                     cache=cache if label == "accelerated" else None)
                result.pop("library")
                data[label] = result
                manifests[label] = json.loads((dest / "inputs.json").read_text("utf-8"))
            a, b = manifests["official"], manifests["accelerated"]
            if a["inputs"] != b["inputs"] or a["external"] != b["external"]:
                raise ValueError("Input changed between builds")
            outputs = a["outputs"].keys() | b["outputs"].keys()
            different = sum(a["outputs"].get(p) != b["outputs"].get(p) for p in outputs)
            observations.append(dict(project=i+1, native_tactics=extra, outputs=len(outputs),
                                     different=different, builds=data))
    finally:
        os.chdir(previous)
        if saved is None:
            os.environ.pop("LEAN_PATH", None)
        else:
            os.environ["LEAN_PATH"] = saved
    return observations


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("targets", nargs="+")
    cli.add_argument("--cache", type=Path, required=True)
    cli.add_argument("--previous", type=Path, help="First build an earlier project with the same targets")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--threads", type=int, default=4)
    cli.add_argument("--fast-first", action="store_true")
    args = cli.parse_args()
    projects = [Path.cwd()]
    if args.previous:
        projects.insert(0, args.previous.resolve())
    with TemporaryDirectory(prefix="leansprint-bench-") as tmp:
        results = compare(projects, args.cache.resolve(), args.targets, Path(tmp),
                          args.jobs, args.threads, args.fast_first)
    print(json.dumps(dict(jobs=args.jobs, threads=args.threads, observations=results), indent=2))
    return int(any(row["different"] for row in results))


if __name__ == "__main__":
    sys.exit(main())
