"""Write a Lean draft from literal source blocks shared across files and revisions."""

from __future__ import annotations

import argparse
from collections import Counter
import json
from pathlib import Path
import re
import shutil
from tempfile import TemporaryDirectory

from batch import Batch, anonymous_sections, header, name, stamp
from graph import module_path, options
from premises import without_comments
from revise import replace

CONFIG = ("lakefile.toml", "lean-toolchain", "lake-manifest.json")


def project_sources(root):
    for lib in options(root):
        top = root / name(lib)
        for path in [top.with_suffix(".lean"), *sorted(top.rglob("*.lean"))]:
            if path.is_file():
                if not path.resolve().is_relative_to(root):
                    raise ValueError("Source outside project")
                mod = name(".".join(path.relative_to(root).with_suffix("").parts))
                if path != root / module_path(mod).with_suffix(".lean"):
                    raise ValueError(f"Use one file per dotted module name: {path}")
                yield mod, path


def factor(code):
    """Factor repeated contiguous lines. Preserve exact whitespace across all block boundaries."""
    lines = {m: text.splitlines(keepends=True) for m, text in code.items()}
    blocks = {}
    for n in (32, 24, 16, 12, 8, 6, 4, 3, 2, 1):
        counts = Counter()
        for items in lines.values():
            start = 0
            for i, part in enumerate(items):
                if not isinstance(part, str):
                    start = i+1
                elif i+1-start >= n:
                    counts[tuple(items[i+1-n:i+1])] += 1
        candidates = {k for k, count in counts.items() if count > 1 and
                      (count-1) * sum(map(len, k)) > 22*count+16}
        if not candidates:
            continue
        names = {}
        for mod, items in lines.items():
            out = []
            i = 0
            while i < len(items):
                seq = tuple(items[i:i+n])
                if all(isinstance(t, str) for t in seq) and seq in candidates:
                    k = names.setdefault(seq, str(len(blocks)+1))
                    blocks[k] = "".join(seq)
                    out.append(dict(use=k))
                    i += n
                else:
                    out.append(items[i])
                    i += 1
            lines[mod] = out
    counts = Counter(part["use"] for items in lines.values() for part in items if isinstance(part, dict))
    modules = {}
    for mod, items in lines.items():
        parts, literal = [], []
        for item in items:
            if isinstance(item, str):
                literal.append(item)
            elif counts[item["use"]] == 1:
                literal.append(blocks.pop(item["use"]))
            else:
                if literal:
                    parts.append("".join(literal))
                    literal.clear()
                parts.append(item)
        if literal:
            parts.append("".join(literal))
        modules[mod] = parts
    return dict(blocks=blocks, modules=modules)


def expand(plan, sources):
    """No templating language. A fragment is a string, shared block or existing source range."""
    if (not isinstance(plan, dict) or plan.keys() - {"blocks", "modules"}
            or not isinstance(plan.get("modules"), dict) or not plan["modules"]):
        raise ValueError("Expected modules and optional shared blocks")
    blocks = plan.get("blocks", {})
    if not isinstance(blocks, dict) or not all(k.strip() and isinstance(v, str) for k, v in blocks.items()):
        raise ValueError("Each named block must be literal Lean text")
    used = set()
    prior = {}

    def fragment(part):
        if isinstance(part, str):
            return part
        if not isinstance(part, dict):
            raise ValueError("Expected a string, use, or from reference")
        if isinstance(part.get("use"), str) and not part.keys() - {"use", "replace"}:
            key = part["use"]
            if key not in blocks:
                raise ValueError(f"Missing shared block {key}")
            used.add(key)
            text = blocks[key]
        elif isinstance(part.get("from"), str) and not part.keys() - {"from", "lines", "replace"}:
            mod = name(part["from"])
            if mod not in sources:
                raise ValueError(f"Unknown old module {mod}")
            if mod not in prior:
                prior[mod] = sources[mod].read_text("utf-8-sig")
            text = prior[mod]
            if "lines" in part:
                span, lines = part["lines"], text.splitlines(keepends=True)
                if (not isinstance(span, list) or len(span) != 2 or any(type(i) is not int for i in span)
                        or not 1 <= span[0] <= span[1] <= len(lines)):
                    raise ValueError(f"Bad inclusive line range in {mod}")
                text = "".join(lines[span[0]-1:span[1]])
        else:
            raise ValueError("Use one of use or from in a fragment")
        if "replace" in part:
            edits = part["replace"]
            if not isinstance(edits, dict) or not edits:
                raise ValueError("Expected literal replacements")
            text = replace(text, edits)
            if text is None:
                raise ValueError("A literal replacement did not match its source block")
        return text

    result = {}
    for mod, items in plan["modules"].items():
        name(mod)
        if not isinstance(items, list):
            raise ValueError(f"Expected a list of fragments for {mod}")
        text = "".join(map(fragment, items))
        if not text.strip():
            raise ValueError(f"Empty module {mod}")
        result[mod] = text
    if blocks.keys() - used:
        raise ValueError(f"Unreferenced blocks: {sorted(blocks.keys() - used)}")
    return result


def compact(obj):
    return json.dumps(obj, ensure_ascii=False, separators=(",", ":"))


def regroup(groups, sources):
    """Combine legacy sources into an explicit draft layout. Keep the proof bodies."""
    if not isinstance(groups, dict) or not groups:
        raise ValueError("Supply a nonempty mapping of draft modules to ordered source lists")
    owner = {}
    for dest, members in groups.items():
        name(dest)
        if not isinstance(members, list) or not members:
            raise ValueError(f"Expected an ordered source list for {dest}")
        for n in members:
            if not isinstance(n, str) or n not in sources or n in owner:
                raise ValueError(f"Expected an existing source exactly once, got {n!r}")
            if n.split(".")[0] != dest.split(".")[0]:
                raise ValueError(f"Keep {n} in its original library")
            owner[n] = dest
    if missing := sources.keys() - owner.keys():
        raise ValueError(f"Unassigned sources: {sorted(missing)}")
    result = {}
    for dest, members in groups.items():
        imports, chunks, seen = {}, [], set()
        for n in members:
            text = sources[n].read_text("utf-8-sig")
            modern, deps, start = header(text, sources[n])
            if modern:
                raise ValueError(f"Groups require legacy sources, found a module header in {n}")
            for d, _ in deps:
                target = owner.get(d, d)
                if d not in owner and d in groups:
                    raise ValueError(f"New name {d} would shadow an external import")
                if target != dest:
                    imports[target] = None
                elif d not in seen:
                    raise ValueError(f"Place {d} before {n} in {dest}")
            seen.add(n)
            lines = text.split("\n")
            # Keep license comments, including commented-out imports.
            prefix = "\n".join(lines[:start])
            visible = without_comments(prefix).split("\n") if start else []
            comments = []
            for raw, line in zip(lines[:start], visible, strict=True):
                if not line.strip():
                    comments.append(raw)
                elif not re.fullmatch(r"[ \t]*import[ \t]+[\w.']+[ \t]*", raw):
                    raise ValueError(f"Use plain import lines in {n} and keep comments on separate lines")
            body = "\n".join(lines[start:])
            if len(members) == 1:
                # Leave the body and its original final newline intact.
                chunks.extend([*comments, body])
            elif body.strip() or comments:
                chunks.extend(["", "-- "+n, *comments])
                chunks.extend(["section", body])
                chunks.extend(["end"] * (1 + anonymous_sections(body)))
        head = "".join(f"import {m}\n" for m in imports)
        result[dest] = head + "\n".join(chunks) + ("\n" if len(members) > 1 else "")
    return result, {n: d for n, d in owner.items() if n != d}


def run(root, out, *, plan=None, select=()):
    root = root.resolve()
    if out.exists() or out.is_symlink():
        raise ValueError("Choose a new destination")
    out = out.resolve()
    if plan is None and out.suffix.lower() != ".json":
        raise ValueError("Use a .json output for the block plan")
    libraries = options(root)
    sources = dict(project_sources(root))
    before = {p: stamp(p) for p in [*sources.values(), *(root / f for f in CONFIG)]}
    if not all(s[1] for p, s in before.items() if p.name in CONFIG):
        raise ValueError("Use a pinned Lean project with a Lake manifest")
    moved = None
    if plan is None:
        code = {m: f.read_text("utf-8-sig") for m, f in sources.items()
                if not select or any(m == n or m.startswith(n+".") for n in select)}
        if not code or any(not any(m == n or m.startswith(n+".") for m in code) for n in select):
            raise ValueError("Select existing modules or subtrees")
        spec = factor(code)
        if expand(spec, {}) != code:
            raise ValueError("Source compression failed to round-trip")
    else:
        if out.is_relative_to(root):
            raise ValueError("Keep the new checkout outside the source project")
        spec = json.loads(plan.read_text("utf-8-sig"))
        if isinstance(spec, dict) and spec.keys() == {"groups"}:
            code, moved = regroup(spec["groups"], sources)
        else:
            code = expand(spec, sources)
        names = {}
        for mod in set(sources).union(code):
            if mod.split(".")[0] not in libraries:
                raise ValueError(f"Missing lean_lib for {mod}")
            if mod.casefold() in names:
                raise ValueError(f"Conflicting module names: {mod} and {names[mod.casefold()]}")
            names[mod.casefold()] = mod
    out.parent.mkdir(exist_ok=True, parents=True)
    with TemporaryDirectory(dir=out.parent) as tmp:
        dest = Path(tmp) / "result"
        if plan is None:
            dest.write_text(compact(spec)+"\n", "utf-8", newline="\n")
        else:
            dest.mkdir()
            for f in CONFIG:
                shutil.copyfile(root / f, dest / f)
            output_modules = code if moved is not None else set(code).union(sources)
            for mod in output_modules:
                target = dest / module_path(mod).with_suffix(".lean")
                target.parent.mkdir(exist_ok=True, parents=True)
                if mod in code:
                    target.write_text(code[mod], "utf-8", newline="\n")
                else:
                    shutil.copyfile(sources[mod], target)
            if moved is not None:
                # Contracting nodes in an acyclic graph can create an import cycle.
                Batch(dest, dest / ".lake/build/lib/lean", list(code), all_sources=True)
        if any(stamp(p) != s for p, s in before.items()):
            raise ValueError("Inputs changed while composing the new draft")
        if out.exists():
            raise ValueError("Output path already exists")
        dest.rename(out)
    return dict(scope="draft_sources" if plan else "source_blocks", modules=len(code),
                **({"relocated": moved} if moved is not None else {}),
                blocks=len(spec.get("blocks", {})), source_chars=sum(len(s) for s in code.values()),
                compact_json_chars=len(compact(spec)), replaced=sorted(sources.keys() & code.keys()) if plan else [])


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    args = cli.add_mutually_exclusive_group(required=True)
    args.add_argument("--pack", nargs="*", type=name, metavar="MODULE", help="Factor existing modules into a plan")
    args.add_argument("--plan", type=Path, help="Write a separate draft with new and revised modules")
    cli.add_argument("--out", required=True, type=Path)
    args = cli.parse_args(argv)
    print(compact(run(Path.cwd(), args.out, plan=args.plan, select=args.pack)))
    return 0
