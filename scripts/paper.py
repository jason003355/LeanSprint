"""Attach source proof passages to Lean goals. Read text as data, never execute TeX."""

from __future__ import annotations

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re

from batch import header, name
import premises

BLOCK = re.compile(r"\\(begin|end)\s*\{(theorem|thm|lemma|lem|proposition|prop|corollary|cor|proof)\}")
TITLE = re.compile(r"\s*\[[^\]]*\]")
LABEL = re.compile(r"\\label\s*\{([^{}\s]+)\}")
REF = re.compile(r"\\(?:[cC]ref|ref|autoref|eqref|nameref)\*?\s*\{([^{}]+)\}")
LINK = re.compile(r"\[`?([\w.']+)`?\]\((?:\./)?([\w./']+)\.lean(?:#L\d+)?\)")
SCHEMA = "paper-excerpts-v1"


def fingerprint(text):
    return sha256(text.encode("utf-8")).hexdigest()


def refs(text):
    return {ref.strip() for group in REF.findall(text) for ref in group.split(",")}


def visible(text):
    """Blank comments, retaining offsets and escaped percent signs."""
    return re.sub(r"\\[\\%]|%[^\n]*", lambda m: " " * len(m[0]) if m[0][0] == "%" else m[0], text)


def tex(text):
    plain = visible(text)
    claims, proofs, notes = {}, [], []
    stack, last = [], None
    for m in BLOCK.finditer(plain):
        kind = m[2]
        if m[1] == "begin":
            stack.append((m, last))
            last = None
            continue
        if not stack or stack[-1][0][2] != kind:
            raise ValueError(f"Unmatched TeX block end for {kind}")
        begin, prior = stack.pop()
        span = begin.start(), m.end()
        last = None
        if kind == "proof":
            prev = prior[0] if prior else None
            gap = plain[prior[1]:begin.start()].strip() if prior else ""
            proofs.append((span, TITLE.match(plain, begin.end()), prev, gap))
            continue
        keys = LABEL.findall(re.split(r"\\begin\s*\{", plain[begin.end():m.start()], 1)[0])
        if len(keys) != 1:
            notes.append(dict(line=text.count("\n", 0, begin.start())+1, reason="needs one claim label"))
            continue
        key, = keys
        if key in claims:
            raise ValueError(f"Repeated claim label {key}")
        claims[key] = dict(statement=span, proofs=[], lean=[], depends=[])
        last = key, m.end()
    if stack:
        raise ValueError(f"Unclosed TeX block for {stack[-1][0][2]}")
    for span, title, prev, gap in proofs:
        line = text.count("\n", 0, span[0])+1
        if title:
            targets = refs(title[0]) & claims.keys()
            key = next(iter(targets)) if len(targets) == 1 else None
        else:
            key = prev if len(gap) <= 400 and not re.search(r"\\(?:begin|end|(?:sub)*section|chapter)\b", gap) else None
            if key and gap:
                notes.append(dict(line=line, reason="review intervening text", label=key))
        if key:
            claims[key]["proofs"].append(span)
        else:
            notes.append(dict(line=line, reason="unassigned proof"))
    return claims, notes


def manual(claims, text, mapping):
    starts = [0] + [m.end() for m in re.finditer("\n", text)]
    if starts[-1] < len(text):
        starts.append(len(text))

    def span(lines):
        if (not isinstance(lines, list) or len(lines) != 2 or any(type(n) is not int for n in lines)
                or not 1 <= lines[0] <= lines[1] < len(starts)):
            raise ValueError(f"Expected an inclusive line range in the source, got {lines!r}")
        return starts[lines[0]-1], starts[lines[1]]

    if not isinstance(mapping, dict):
        raise ValueError("Expected a mapping of labels to source ranges and Lean names")
    for key, item in mapping.items():
        if (not key.strip() or not isinstance(item, dict)
                or item.keys() - {"statement", "proofs", "lean", "depends"}):
            raise ValueError(f"Invalid paper entry for {key!r}")
        row = claims.setdefault(key, dict(proofs=[], lean=[], depends=[]))
        if "statement" in item:
            row["statement"] = span(item["statement"])
        if "statement" not in row:
            raise ValueError(f"Missing source statement for {key}")
        for field in ("proofs", "lean", "depends"):
            if field in item and not isinstance(item[field], list):
                raise ValueError(f"Expected a list of {field} for {key}")
        if "proofs" in item:
            row["proofs"] = [span(pair) for pair in item["proofs"]]
        for ref in item.get("lean", []):
            if not isinstance(ref, str) or ref.count("#") != 1:
                raise ValueError(f"Expected Module#declaration for {key}")
            mod, decl = ref.split("#")
            name(mod)
            if decl != "*":
                name(decl)
            row["lean"].append(ref)
        row["depends"] = item.get("depends", [])
    for key, row in claims.items():
        if any(not isinstance(d, str) or d == key or d not in claims for d in row["depends"]):
            raise ValueError(f"Check prerequisite labels for {key}")


def bind(claims, markdown, root, notes):
    """Match by declaration name. Old line numbers are deliberately ignored."""
    modules = {}
    for i, row in enumerate(markdown.splitlines(), 1):
        if not row.lstrip().startswith("|"):
            continue
        targets = set(re.findall(r"`([^`\s]+)`", row)) & claims.keys()
        if not targets:
            continue
        if len(targets) != 1:
            notes.append(dict(row=i, reason="ambiguous claim row"))
            continue
        for short, path in LINK.findall(row):
            mod = name(path.replace("/", "."))
            if mod not in modules:
                f = root / (path + ".lean")
                names = []
                if f.is_file() and f.resolve().is_relative_to(root.resolve()):
                    code = premises.without_comments(f.read_text("utf-8-sig"))
                    names = [n for _, _, n, _, _ in premises.headings(code)]
                modules[mod] = names
            hits = [d for d in modules[mod] if d == short or d.endswith("." + short)]
            if len(hits) != 1:
                notes.append(dict(row=i, reason="missing or ambiguous Lean name", lean=mod+"#"+short))
                continue
            claims[next(iter(targets))]["lean"].append(mod+"#"+hits[0])


def neighbors(claims, root):
    """Shortest local import chains to labeled users. These are reading hints only."""
    root = root.resolve()
    wave = defaultdict(dict)
    for key, row in claims.items():
        for ref in row["lean"]:
            mod = ref.split("#")[0]
            wave[mod][key] = [mod]
    nearby, seen = {}, set()
    while wave:
        seen.update(wave)
        upcoming = defaultdict(dict)
        for mod, labels in sorted(wave.items()):
            f = root / Path(*name(mod).split(".")).with_suffix(".lean")
            if not f.is_file() or not f.resolve().is_relative_to(root):
                continue
            nearby[mod] = labels
            with f.open(encoding="utf-8-sig") as source:
                prefix = source.read(32768)
            if len(prefix) == 32768:
                prefix = prefix.rpartition("\n")[0]
            for dep, _ in header(prefix, f)[1]:
                if dep not in seen:
                    for k, chain in labels.items():
                        upcoming[dep].setdefault(k, [dep, *chain])
        wave = upcoming
    return nearby


def build(source, *, mapping=None, links=None, root=None):
    text = source.read_text("utf-8-sig")
    is_tex = source.suffix.lower() == ".tex"
    claims, notes = tex(text) if is_tex else ({}, [])
    if mapping:
        manual(claims, text, json.loads(mapping.read_text("utf-8-sig")))
    if not claims:
        raise ValueError("No labeled claims. Supply --map with explicit source line ranges.")
    if links:
        bind(claims, links.read_text("utf-8-sig"), root or Path.cwd(), notes)
    plain = visible(text) if is_tex else text
    for key, row in claims.items():
        parts = [plain[a:b] for a, b in [row["statement"], *row["proofs"]]]
        links_to = refs("\n".join(parts)) & claims.keys() if is_tex else set()
        row["depends"] = sorted((links_to | set(row["depends"])) - {key})
        row["lean"] = sorted(set(row["lean"]))
        row["digests"] = [fingerprint(p) for p in parts]
    return dict(schema=SCHEMA, source=str(source.resolve()), sha256=fingerprint(text), claims=claims,
                notes=notes, nearby=neighbors(claims, root or Path.cwd()))


def changes(old, new):
    """Text review queue across both versions, including removed dependencies."""
    left, right = old["claims"], new["claims"]
    touched = {}
    followers = defaultdict(set)
    for table in (left, right):
        for key, row in table.items():
            for parent in row["depends"]:
                followers[parent].add(key)
    for k in sorted(left.keys() | right.keys()):
        if k not in left or k not in right:
            touched[k] = ["added" if k in right else "removed"]
            continue
        a, b = left[k], right[k]
        reasons = [field for field, changed in (
            ("statement", a["digests"][0] != b["digests"][0]), ("proof", a["digests"][1:] != b["digests"][1:]),
            ("depends", a["depends"] != b["depends"]), ("lean", a["lean"] != b["lean"])) if changed]
        if reasons:
            touched[k] = reasons
    pending, seen = list(touched), set(touched)
    while pending:
        extra = followers[pending.pop()] - seen
        seen.update(extra)
        pending.extend(extra)
    return dict(changed=touched, downstream=sorted(seen - touched.keys()),
                review=sorted({ref for k in seen for t in (left, right) for ref in t.get(k, {}).get("lean", [])}))


def read(path):
    obj = json.loads(path.read_text("utf-8-sig"))
    if not isinstance(obj, dict) or obj.get("schema") != SCHEMA:
        raise ValueError("Expected a local index made by paper")
    return obj


class Passages:
    """Return one copy of each passage per packet, with bounded inline excerpts."""
    def __init__(self, index):
        data = read(index)
        self.source = Path(data["source"])
        self.text = self.source.read_text("utf-8-sig")
        if fingerprint(self.text) != data["sha256"]:
            raise ValueError("The paper changed. Refresh its index before using it.")
        self.claims = data["claims"]
        self.targets = defaultdict(list)
        self.nearby = data["nearby"]
        self.reading = set()
        for key, row in self.claims.items():
            for ref in row["lean"]:
                self.targets[ref].append(key)
        self.excerpts = {}
        self.budget = 14000

    def fetch(self, key, *, full=False):
        if key not in self.claims:
            raise ValueError(f"Unknown paper label {key!r}")
        row = self.claims[key]

        def excerpt(span, cap):
            a, b = span
            if not 0 <= a < b <= len(self.text):
                raise ValueError(f"Invalid paper excerpt for {key}")
            n = b-a if full else min(b-a, cap, self.budget)
            if not full:
                self.budget -= n
            return dict(lines=[self.text.count("\n", 0, a)+1, self.text.count("\n", 0, b-1)+1],
                        text=self.text[a:a+n], truncated=n < b-a)
        return dict(statement=excerpt(row["statement"], 1600), proofs=[excerpt(p, 5000) for p in row["proofs"]],
                    depends=row["depends"], lean=row["lean"])

    def attach(self, entry, mod, decl, *, claim=None):
        keys = set(self.targets.get(mod+"#*", []))
        if decl:
            keys.update(self.targets.get(mod+"#"+decl, []))
        if claim in self.claims:
            keys.add(claim)
        if keys:
            entry["paper"] = sorted(keys)
            for k in sorted(keys):
                if k not in self.excerpts:
                    self.excerpts[k] = self.fetch(k)

    def suggest(self, group):
        """Keep a related paper passage separate from an exact declaration link."""
        if all("paper" in g for g in group["goals"]):
            return
        matches = self.nearby.get(group["module"], {})
        if matches:
            group["related_claims"] = dict(labels=sorted(matches), import_distance=len(next(iter(matches.values())))-1)
        if len(matches) == 1:
            key, path = next(iter(matches.items()))
            group["related_claims"]["path_at_index"] = path
            if len(path) <= 5:
                self.reading.add(key)

    def packet(self):
        for key in sorted(self.reading):
            if key not in self.excerpts and self.budget:
                self.excerpts[key] = self.fetch(key)
        return dict(source=self.source.name, excerpts=self.excerpts)


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("source", type=Path, help="TeX or plain text source, or an index with --label")
    cli.add_argument("--links", type=Path, help="Markdown table of paper labels and Lean declaration links")
    cli.add_argument("--map", dest="mapping", type=Path, help="Explicit source ranges and Module#declaration names")
    cli.add_argument("--out", type=Path, help="New local index, outside published code")
    cli.add_argument("--previous", type=Path, help="Compare with a saved index of the previous version")
    cli.add_argument("--label", help="Read the full indexed statement and proof")
    args = cli.parse_args(argv)
    if args.label:
        if any((args.out, args.previous, args.links, args.mapping)):
            cli.error("Use paper INDEX --label LABEL")
        print(json.dumps(Passages(args.source).fetch(args.label, full=True), ensure_ascii=False))
        return 0
    if not args.out:
        cli.error("Choose a new --out path")
    data = build(args.source, mapping=args.mapping, links=args.links)
    rows = data["claims"]
    report = dict(labels=len(rows), proofs=sum(len(r["proofs"]) for r in rows.values()),
                  bindings=sum(len(r["lean"]) for r in rows.values()),
                  no_proof=[k for k, r in rows.items() if not r["proofs"]],
                  unbound=[k for k, r in rows.items() if not r["lean"]], notes=data["notes"])
    if args.previous:
        report["revision"] = changes(read(args.previous), data)
    with args.out.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(data, stream, ensure_ascii=False, indent=2)
        stream.write("\n")
    print(json.dumps(report, ensure_ascii=False))
    return 0
