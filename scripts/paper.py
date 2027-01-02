"""Attach source proof passages to Lean goals. Read text as data, never execute TeX."""

from __future__ import annotations

import argparse
from bisect import bisect_right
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
HEADINGS = re.compile(
    r"(?i)^\s*(?:(?:theorem|proposition|lemma|claim|corollary|definition|example|"
    r"assumption|algorithm)(?=\s*(?:\d|[.:(]|[a-z]\b|$))|(?:appendix|proof)\b|"
    r"定理|引理|命题|推论|证明|附录|定义)")


def page_selection(spec, count):
    selected = {}
    for part in spec.split(","):
        match = re.fullmatch(r"(\d+)(?:-(\d+))?", part.strip())
        if not match:
            raise ValueError("Use physical PDF page numbers, e.g. --pages 2,5-7")
        first, last = int(match[1]), int(match[2] or match[1])
        if not 1 <= first <= last <= count:
            raise ValueError(f"PDF page range {part!r} is outside 1–{count} or reversed")
        selected.update(dict.fromkeys(range(first, last+1)))
    return list(selected)


def pdf(path, *, pages=None, images=None):
    """Use one-based physical pages and continuous line numbers across the PDF."""
    try:
        import pymupdf
    except ImportError as exc:
        raise ValueError("The PDF reader requires the optional PyMuPDF package") from exc
    raw = path.read_bytes()
    lines, starts, notes = [], [], []
    with pymupdf.open(stream=raw, filetype="pdf") as doc:
        if doc.needs_pass or not len(doc):
            raise ValueError("Expected a readable, unlocked PDF with at least one page")
        selected = page_selection(pages, len(doc)) if pages else []
        wanted = set(selected)
        if images:
            images.mkdir(parents=True, exist_ok=False)
        for number in range(1, max(wanted, default=len(doc)) + 1):
            page = doc[number - 1]
            starts.append(len(lines)+1)
            text = page.get_text("text")
            lines.extend(text.splitlines() or [""])
            if wanted and number not in wanted:
                continue
            if not text.strip():
                notes.append(dict(page=number, reason="no extracted text, inspect the page image"))
            elif any(kind == "ignore-text" for kind, _ in page.get_bboxlog()):
                notes.append(dict(page=number, reason="invisible text layer, verify formulas on the image"))
            elif "\ufffd" in text:
                notes.append(dict(page=number, reason="unreadable characters, inspect the page image"))
            if images and number in wanted:
                page.get_pixmap(dpi=144).save(str(images / f"page-{number}.png"))
    return lines, starts, sha256(raw).hexdigest(), notes, selected


def show_pdf(source, pages, images):
    lines, starts, _, notes, selected = pdf(source, pages=pages, images=images)
    ends = [i-1 for i in starts[1:]] + [len(lines)]
    if pages:
        for i in selected:
            print(f"PDF page {i}")
            for n in range(starts[i-1], ends[i-1]+1):
                print(f"{n}  {lines[n-1]}")
            for note in notes:
                if note["page"] == i:
                    print(note["reason"])
            if images:
                print(images / f"page-{i}.png")
        return
    hints = [dict(page=bisect_right(starts, n), line=n, text=line.strip()[:120])
             for n, line in enumerate(lines, 1) if HEADINGS.match(line)]
    print(json.dumps(dict(pages=len(starts), page_first_lines=starts, lines=len(lines),
                          possible_headings=hints, notes=notes), ensure_ascii=False))


def document(source):
    if source.suffix.lower() == ".pdf":
        lines, starts, digest, notes, _ = pdf(source)
        return "\n".join(lines)+"\n", dict(pdf_sha256=digest, page_starts=starts), notes
    return source.read_text("utf-8-sig"), {}, []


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


LABELLED = re.compile(
    r"(theorem|proposition|lemma|claim|corollary|定理|引理|命题|推论)"
    r"\s*([A-Z]?\d+(?:\.\d+)*|[A-Z]\.\d+(?:\.\d+)*)(?![A-Za-z0-9_]|\.\d)", re.I)
HEADING = re.compile(r"^[ \t]*(?:#+[ \t]+)?[*_ ]*", re.M)
PROOF = re.compile(r"(?:proof\b|证明)(?:\s+(?:of\s+)?)?", re.I)
END = re.compile(r"(?:□|■|∎|◻|告证|证毕|Q\.?\s*E\.?\s*D\.?)\s*[*_ ]*$", re.I)


def label(match):
    kind = match[1].title()
    sep = " " if kind.isascii() else ""
    return kind + sep + match[2].upper()


def numbered(text):
    """Conservative proposals for numbered prose. Human review is still required."""
    lines = text.split("\n")
    result, notes = {}, []
    active = proof = None

    def finish(end):
        nonlocal active, proof
        while end and not lines[end-1].strip():
            end -= 1
        if active:
            result[active]["statement"][1] = end
        if proof:
            result[proof]["proofs"][-1][1] = end
        active = proof = None

    for n, raw in enumerate(lines, 1):
        line = raw[HEADING.match(raw).end():]
        m, p = LABELLED.match(line), PROOF.match(line)
        if m and (tail := line[m.end():]) and not re.match(r"^\s*(?:$|[\])（(.:：。*_\-—])", tail):
            m = None
        if m:
            finish(n-1)
            key = label(m)
            if key in result:
                raise ValueError(f"Ambiguous heading {key} at line {n}. Supply explicit --map.")
            active = key
            result[key] = dict(statement=[n, n], proofs=[])
        elif p and (active or LABELLED.match(line, p.end())):
            target = LABELLED.match(line, p.end())
            key = label(target) if target else active
            finish(n-1)
            if key in result:
                proof = key
                result[key]["proofs"].append([n, n])
            else:
                notes.append(dict(line=n, reason="unassigned proof"))
        elif raw.lstrip().startswith("#") or re.match(
                r"^(?:references|bibliography|acknowledg[e]?ments|appendix|参考文献)\b", line, re.I):
            finish(n-1)
        if proof and END.search(line):
            finish(n)
    finish(len(lines))
    for key, row in result.items():
        parts = ["\n".join(lines[a-1:b]) for a, b in [row["statement"], *row["proofs"]]]
        row["depends"] = sorted(({label(m) for m in LABELLED.finditer("\n".join(parts))}
                                  & result.keys()) - {key})
        notes.append(dict(label=key, line=row["statement"][0],
                          reason="review inferred boundaries" if row["proofs"] else "no attached proof"))
    return result, notes


def build(source, *, mapping=None, links=None, root=None, auto=False):
    text, meta, notes = document(source)
    is_tex = source.suffix.lower() == ".tex"
    claims, notes = tex(text) if is_tex else ({}, notes)
    if mapping:
        manual(claims, text, json.loads(mapping.read_text("utf-8-sig")))
    elif auto and not is_tex:
        inferred, review = numbered(text)
        manual(claims, text, inferred)
        notes.extend(review)
    if not claims:
        raise ValueError("No labeled claims. Supply --map with explicit source line ranges.")
    if links:
        bind(claims, links.read_text("utf-8-sig"), root or Path.cwd(), notes)
    plain = visible(text) if is_tex else text
    for key, row in claims.items():
        parts = [plain[a:b] for a, b in [row["statement"], *row["proofs"]]]
        if meta and any(not part.strip() for part in parts):
            raise ValueError(f"Empty PDF passage for {key}. Inspect the page and check the line range.")
        links_to = refs("\n".join(parts)) & claims.keys() if is_tex else set()
        row["depends"] = sorted((links_to | set(row["depends"])) - {key})
        row["lean"] = sorted(set(row["lean"]))
        row["digests"] = [fingerprint(p) for p in parts]
    return dict(schema=SCHEMA, source=str(source.resolve()), sha256=fingerprint(text), claims=claims,
                notes=notes, nearby=neighbors(claims, root or Path.cwd()), **meta)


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
    diff = dict(changed=touched, downstream=sorted(seen - touched.keys()),
                review=sorted({ref for k in seen for t in (left, right) for ref in t.get(k, {}).get("lean", [])}))
    if old.get("pdf_sha256") != new.get("pdf_sha256"):
        diff["pdf_changed"] = True
    return diff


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
        self.text, meta, notes = document(self.source)
        self.pages = meta.get("page_starts")
        self.review_pages = {note["page"] for note in notes}
        if (fingerprint(self.text) != data["sha256"] or meta.get("pdf_sha256") != data.get("pdf_sha256")
                or self.pages != data.get("page_starts")):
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
            lines = [self.text.count("\n", 0, a)+1, self.text.count("\n", 0, b-1)+1]
            result = dict(lines=lines, text=self.text[a:a+n], truncated=n < b-a)
            if self.pages:
                result["pages"] = [bisect_right(self.pages, line) for line in lines]
                start, end = result["pages"]
                flagged = sorted(p for p in self.review_pages if start <= p <= end)
                if flagged:
                    result["inspect_images"] = flagged
            return result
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
    cli.add_argument("source", type=Path, help="PDF, TeX, plain text, or an index with --label")
    cli.add_argument("--pages", help="Read numbered PDF lines on physical pages, e.g. 2,5-7")
    cli.add_argument("--images", type=Path, help="Render selected PDF pages as PNGs in a new directory")
    cli.add_argument("--links", type=Path, help="Markdown table of paper labels and Lean declaration links")
    cli.add_argument("--map", dest="mapping", type=Path, help="Explicit source ranges and Module#declaration names")
    cli.add_argument("--out", type=Path, help="New local index, outside published code")
    cli.add_argument("--previous", type=Path, help="Compare with a saved index of the previous version")
    cli.add_argument("--label", help="Read the full indexed statement and proof")
    args = cli.parse_args(argv)
    if args.images and not args.pages:
        cli.error("--images requires --pages")
    if args.pages is not None or (args.source.suffix.lower() == ".pdf" and not args.out):
        if (args.source.suffix.lower() != ".pdf" or args.pages == "" or
                any((args.out, args.previous, args.links, args.mapping, args.label))):
            cli.error("Use paper FILE.pdf [--pages 2,5-7 [--images NEW_DIR]] for reading")
        show_pdf(args.source, args.pages, args.images)
        return 0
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
