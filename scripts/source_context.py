"""Return focused excerpts from current and prior Lean modules without starting Lean."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re

from batch import name, stamp
from premises import headings, without_comments
from transfer import HOLE, declarations

BUDGET = 24000
SCOPE = re.compile(r"^(?:(?:public|noncomputable|private) )*(?:namespace|section|variable|open|"
                   r"include|omit|local|import|def|abbrev|structure|inductive|class|notation)\b")


def local(root, value):
    path = Path(value)
    if path.drive.startswith("\\\\"):
        raise ValueError("Use a local path")
    p = (root / path).resolve()
    if not p.is_relative_to(root):
        raise ValueError("Keep current and prior sources inside the project")
    return p


def read_file(path):
    before = stamp(path)
    if not path.is_file() or before[1] > 4 * 1024**2:
        raise ValueError(f"Expected a local Lean file of at most 4 MiB: {path.name}")
    text = path.read_text("utf-8-sig")
    if stamp(path) != before:
        raise ValueError(f"Source changed while reading {path.name}")
    return text


def outline(text):
    code = without_comments(text)
    labels = {h.start(): (line, full) for h, line, full, _, _ in headings(code)}
    for h, sig, pos, body in declarations(code, holes=True):
        if h.start() not in labels:
            continue
        start, full = labels[h.start()]
        first = start + code.count("\n", h.start(), pos)
        yield full, sig, start, first, first + body.count("\n"), bool(HOLE.fullmatch(body.strip()))


def clip(lines, order, budget):
    """Keep whole lines with their original line numbers across elisions."""
    chosen = set()
    for n in order:
        if n in chosen or not 1 <= n <= len(lines):
            continue
        size = len(lines[n-1]) + 12
        if size <= budget:
            chosen.add(n)
            budget -= size
        if budget < 12:
            break
    out = []
    last = -1
    for n in sorted(chosen):
        if n != last + 1:
            out.append(f"[L{n}]")
        out.append(lines[n-1])
        last = n
    return "\n".join(out), chosen


def excerpts(current, previous=None, *, targets=(), limit=BUDGET):
    rows = list(outline(current))
    lines = current.split("\n")
    required = set(targets)
    old = {}
    if previous:
        for row in outline(previous):
            if not row[5]:
                old[row[0]] = None if row[0] in old else row
    slots, important, prior, around = [], [], [], []
    hidden = set()
    for full, sig, start, first, end, hole in rows:
        if not (full in required or full.rsplit(".", 1)[-1] in required or (not required and hole)):
            hidden.update(range(first+1, end+1))
            continue
        important.extend(range(start, end+2))
        around.extend(range(max(1, start-14), start))
        item = dict(name=full, line=start, body_line=first)
        if old.get(full):
            _, earlier, begin, _, last, _ = old[full]
            item.update(prior_line=begin, same_header_tokens=earlier == sig)
            prior.extend(range(begin, last+1))
        slots.append(item)
    nearby = [n for n in around if n not in hidden]
    scope = [n for n, line in enumerate(lines, 1) if SCOPE.match(line)]
    context = [n for n, line in enumerate(lines, 1) if n not in hidden and line.strip()]
    old_text, selected = clip((previous or "").split("\n"), prior, limit//3)
    text, shown = clip(lines, important + nearby + scope + context + list(range(1, len(lines)+1)),
                       limit-len(old_text))
    incomplete = any(n <= len(lines) and n not in shown for n in important)
    return dict(targets=slots[:100], total_targets=len(slots), source=text, lines=len(lines),
                omitted=len(lines)-len(shown), incomplete_targets=incomplete or len(slots)>100,
                prior=old_text, prior_truncated=bool(set(prior)-selected))


def context(modules, donor=None, targets=(), src="."):
    root = Path.cwd().resolve()
    base = local(root, src)
    prior = local(root, donor) if donor else None
    if not 1 <= len(modules) <= 8 or len(set(modules)) != len(modules):
        raise ValueError("Select 1 to 8 distinct modules")
    if prior and (not prior.exists() or (prior.is_file() and
             (prior.suffix != ".lean" or len(modules) != 1))):
        raise ValueError("Specify a prior tree, or one prior Lean file for one module")
    result = {}
    for mod in modules:
        rel = Path(*name(mod).split(".")).with_suffix(".lean")
        current = local(root, base/rel)
        old = local(root, prior/rel) if prior and prior.is_dir() else prior
        previous = read_file(old) if old and old.is_file() else None
        result[mod] = excerpts(read_file(current), previous, targets=targets, limit=BUDGET//len(modules))
        result[mod]["file"] = current.relative_to(root).as_posix()
        if previous is not None:
            result[mod]["donor"] = old.relative_to(root).as_posix()
    return dict(scope="lexical_excerpts", modules=result,
                note="[L#] starts an excerpt at that line. Check omitted ranges if needed. "
                     "Names, headers and old proofs are hints. Verify saved proofs with Lean.")


def main(argv):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("modules", nargs="+")
    parser.add_argument("--from", dest="donor")
    parser.add_argument("--src", default=".")
    parser.add_argument("--targets", nargs="+", default=[])
    args = parser.parse_args(argv)
    print(json.dumps(context(**vars(args)), ensure_ascii=False))
    return 0
