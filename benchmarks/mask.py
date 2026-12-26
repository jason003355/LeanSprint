"""Create a separate proof-recovery exercise from a trusted, complete Lean project."""
import argparse
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import graph
from transfer import declarations, sources


def mask(source):
    bodies = list(declarations(source))
    for _, _, pos, body in reversed(bodies):
        source = source[:pos] + "by sorry" + source[pos+len(body):]
    return source, len(bodies)


def create(project, out, previous=None, modules=()):
    project, out = project.resolve(), out.resolve()
    previous = previous.resolve(strict=True) if previous else None
    if out.exists() or out.is_relative_to(project) or (previous and out.is_relative_to(previous)):
        raise ValueError("Pick a new directory outside the source projects")
    if previous is not None and (previous == project or not (previous / "lakefile.toml").is_file()):
        raise ValueError("Expected a distinct previous Lean project")
    chosen = {graph.module_path(m).with_suffix(".lean") for m in modules}
    roots = graph.options(project)
    count = changed = total = 0
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        work = Path(tmp) / "draft"
        work.mkdir()
        for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            shutil.copyfile(project / f, work / f)
        matched = set()
        for original in sources(project):
            rel = original.relative_to(project)
            if rel.with_suffix("").parts[0] not in roots:
                continue
            if not original.resolve().is_relative_to(project):
                raise ValueError("Expected local project sources")
            total += 1
            dest = work / rel
            dest.parent.mkdir(exist_ok=True, parents=True)
            if (not chosen or rel in chosen) and (not previous or not (previous / rel).exists()):
                text, n = mask(original.read_text("utf-8-sig"))
                if n:
                    count += n
                    changed += 1
                    matched.add(rel)
                    dest.write_text(text, "utf-8", newline="\n")
                    continue
            shutil.copyfile(original, dest)
        if chosen - matched:
            raise ValueError(f"No eligible proof bodies in {sorted(map(str, chosen-matched))}")
        if not count:
            raise ValueError("No conventional theorem or lemma bodies found")
        work.rename(out)
    return dict(modules=total, masked_modules=changed, masked_bodies=count)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", required=True, type=Path)
    cli.add_argument("--previous", type=Path, help="Only mask files absent in this older checkout")
    cli.add_argument("--modules", nargs="+", default=[], help="Only mask the named modules")
    print(json.dumps(create(Path.cwd(), **vars(cli.parse_args()))))


if __name__ == "__main__":
    main()
