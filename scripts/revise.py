"""Turn small edits to failed proof attempts into ordinary, unverified plan files."""
from __future__ import annotations

import argparse
from collections import Counter
from fnmatch import fnmatchcase
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from batch import name
import brief
from solve import digest
import sweep


def replace(body, changes):
    """Replace all exact occurrences simultaneously. Never apply a rule to its own output."""
    spans = []
    for old, new in changes.items():
        if not old or not isinstance(new, str) or new == old:
            raise ValueError("Use distinct literal text pairs with nonempty anchors")
        start = body.find(old)
        if start < 0:
            return None
        while start >= 0:
            spans.append((start, start+len(old), new))
            start = body.find(old, start+len(old))
    pieces, cursor = [], 0
    for start, end, text in sorted(spans):
        if start < cursor:
            raise ValueError("Overlapping proof edits. Use more specific anchors")
        pieces.extend((body[cursor:start], text))
        cursor = end
    return "".join([*pieces, body[cursor:]])


def edit_lines(body, edits):
    """Splice lines from one rejected body. All coordinates refer to the same attempt."""
    lines, result, cursor, last = body.split("\n"), [], 0, 0
    for edit in edits:
        if not isinstance(edit, list) or len(edit) != 3:
            raise ValueError("Use [first body line, count to remove, new text or null]")
        line, count, text = edit
        if (type(line) is not int or type(count) is not int or count < 0 or
                not max(cursor, last) < line <= len(lines) + 1 - count):
            raise ValueError("Use ordered, non-overlapping lines in the rejected proof body")
        if not isinstance(text, str) and not (count and text is None):
            raise ValueError("Use a string to insert lines or null to delete them")
        result.extend(lines[cursor:line-1])
        if text is not None:
            result.append(text)
        cursor, last = line-1+count, line
    result.extend(lines[cursor:])
    return "\n".join(result)


def propose(results, edits, tree):
    if not isinstance(edits, dict) or not edits:
        raise ValueError("Map module names to proof lines")
    rules, hits = {}, Counter()
    for pattern, changes in edits.items():
        if not isinstance(changes, dict) or not changes:
            raise ValueError(f"Supply edits for {pattern}")
        for line, change in changes.items():
            if line != "*" and (not line.isdecimal() or not line.isascii() or name(pattern) != pattern):
                raise ValueError("Specify one module for a numbered proof")
            if line == "*" and not isinstance(change, dict):
                raise ValueError("A shared rule must use literal replacements")
            if not change or not isinstance(change, (str, dict, list)):
                raise ValueError("Supply a new proof term or an object of literal replacements")
            if (isinstance(change, list) and not all(isinstance(t, str) for t in change)
                    and not all(isinstance(t, list) for t in change)):
                raise ValueError("Use proof alternatives or edits to the rejected proof's lines")
            rules[pattern, line] = change

    if (results / "port.json").is_file() or not (results / "stream.jsonl").is_file():
        report = brief.read(results / "summary.json")
    else:
        report, _ = brief.progress(results)
    plans, base_chars, edited_chars = {}, 0, 0
    for row in report["modules"]:
        module = name(row["module"])
        selected = [(key, obj) for key, obj in rules.items() if fnmatchcase(module, key[0])]
        if row["complete"] or row["errors"] or not selected:
            continue
        rel = Path(*module.split("."))
        data = brief.read(results / rel.with_suffix(".goals.json"))
        if (data["module"] != module or data["source_sha256"] != row["source_sha256"] or
                digest((tree / rel.with_suffix(".lean")).read_text("utf-8-sig")) != row["source_sha256"]):
            raise ValueError(f"Stale proof report for {module}")
        rejected = {str(e.get("site", e["line"])): e["body"] for e in data["rejected"] if "body" in e}
        for line in dict.fromkeys(str(q["line"]) for q in data["pending"]):
            alternatives = []
            for key, change in selected:
                if key[1] not in ("*", line):
                    continue
                by_line = isinstance(change, list) and isinstance(change[0], list)
                if isinstance(change, (str, list)) and not by_line:
                    bodies = [change] if isinstance(change, str) else change
                elif line in rejected:
                    body = edit_lines(rejected[line], change) if by_line else replace(rejected[line], change)
                    if body is None:
                        continue
                    bodies = [body]
                else:
                    continue
                if any(not body.strip() or len(body) > 32768 for body in bodies):
                    raise ValueError(f"Expected a nonempty proof of at most 32768 characters at {module}:{line}")
                hits[key] += 1
                if (isinstance(change, dict) or by_line) and bodies[0] not in alternatives:
                    base_chars += len(rejected[line])
                    edited_chars += (len(json.dumps(change, ensure_ascii=False, separators=(",", ":")))
                                     if by_line else sum(len(k) + len(v) for k, v in change.items()))
                alternatives.extend(body for body in bodies if body not in alternatives)
            if alternatives:
                if len(alternatives) > 16:
                    raise ValueError(f"Too many alternatives at {module}:{line}")
                plans.setdefault(rel, {})[line] = alternatives[0] if len(alternatives) == 1 else alternatives
    missing = sorted(f"{m}:{n}" for m, n in rules if not hits[m, n])
    if missing:
        raise ValueError(f"No matching open proof or literal anchor for {missing}")
    return plans, dict(scope="proposals", modules=len(plans), proofs=sum(map(len, plans.values())),
                       base_chars=base_chars, edit_chars=edited_chars)


def run(results, edits, out, tree):
    if out.exists():
        raise FileExistsError("Use a fresh plan directory")
    plans, report = propose(results, edits, tree)
    out.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=out.parent) as temp:
        work = Path(temp) / "plans"
        for rel, plan in plans.items():
            sweep.write(work / rel.with_suffix(".plan.json"), plan)
        work.rename(out)
    return report


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("results", type=Path, help="Previous port or sweep report")
    cli.add_argument("--out", type=Path, required=True, help="New directory of proposed proof plans")
    cli.add_argument("--tree", type=Path, default=Path.cwd(), help="Original draft tree for sweep")
    cli.add_argument("--edits", type=Path, help="JSON object keyed by module and line. Default: stdin")
    args = cli.parse_args(argv)
    edits = brief.read(args.edits) if args.edits else json.load(sys.stdin)
    print(json.dumps(run(args.results, edits, args.out, args.tree)))
    return 0
