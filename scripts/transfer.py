"""Suggest old proof bodies for empty theorems. Only Lean decides what transfers."""
from __future__ import annotations

from bisect import bisect_right
from collections import Counter, defaultdict
from contextlib import contextmanager
import threading
from dataclasses import dataclass
from difflib import SequenceMatcher
from functools import lru_cache
import os
from pathlib import Path
import re

from batch import stamp

DECL = re.compile(
    r"(?m)^(?:@\[[^\n]*?\][ \t]+)*(?:(?:private|protected|public|noncomputable)[ \t]+)*"
    r"(?:theorem|lemma)[ \t]+(?P<name>[\w']+(?:\.[\w']+)*)")
WORD = re.compile(r"[\w']+|:=|\S")
HOLE = re.compile(r"(?:by\s+)?(?:sorry|admit)\Z")
# A closing delimiter can align with the theorem keyword (e.g. "by { ... }").
END = re.compile(r"(?m)^(?![}\])⟩])\S")
TOKEN = re.compile(r'--[^\n]*|/-|-/|"(?:[^"\\]|\\.)*"|:=|[()\[\]{}⦃⦄⟨⟩]|\b(?:letI?|haveI?|where)\b')


@dataclass(frozen=True)
class Proof:
    file: Path
    line: int
    name: str
    signature: tuple
    body: str


def declarations(source, *, holes=False):
    """Conservative donor heuristic for conventional unindented declarations."""
    for head in DECL.finditer(source):
        end = END.search(source, head.end())
        if end and source.startswith(("where", "termination_by", "decreasing_by", "|"), end.start()):
            continue
        block = source[head.end():end.start() if end else None].rstrip()
        depth = 0
        for token in TOKEN.finditer(block):
            text = token[0]
            if text in ("/-", "-/") or (text in ("let", "letI", "have", "haveI", "where") and not depth):
                break
            if text in "([{⦃⟨":
                depth += 1
            elif text in ")]}⦄⟩":
                depth -= 1
            elif text == ":=" and not depth:
                value = block[token.end():].lstrip()
                if value and (holes or not HOLE.fullmatch(value)):
                    signature = tuple(WORD.findall(block[:token.start()]))
                    yield head, signature, head.end() + len(block) - len(value), value
                break


def sources(path):
    if path.is_file() and path.suffix == ".lean":
        yield path
    elif path.is_dir():
        for folder, dirs, files in os.walk(path):
            dirs[:] = sorted(n for n in dirs if not n.startswith(".") and n != "build")
            for file in sorted(files):
                if file.endswith(".lean"):
                    p = Path(folder) / file
                    if not p.is_symlink():
                        yield p
    else:
        raise ValueError("Expected a trusted Lean file or source tree")


FIXED = frozenset("by at where fun match with true false if then else let do in have show from "
                  "Type Prop Sort Nat Int Real Bool True False _".split())


def symbol(token):
    return token not in FIXED and token[0].isalpha()


def shape(tokens):
    """An index key only. Preserve repeated identifiers and the positions of binders."""
    ids = {}
    return tuple(ids.setdefault(t, len(ids)) if symbol(t) else t for t in tokens)


def adapt(proof, signature):
    """Suggest a simultaneous rename or qualification inferred from two statements.

    No name or type in the target statement is edited. Never rewrite comments,
    quotations or literals. Ambiguous names keep their original spelling.
    """
    src = proof.signature
    if src == signature or max(len(src), len(signature)) > 500:
        return None
    replacements = defaultdict(set)
    if shape(src) == shape(signature):
        for a, b in zip(src, signature):
            if symbol(a):
                replacements[a].add(b)
    else:
        align = SequenceMatcher(None, src, signature, autojunk=False)
        if align.ratio() < .65:
            return None
        for tag, i, j, k, l in align.get_opcodes():
            if tag == "replace" and j-i == l-k == 1 and symbol(src[i]) and symbol(signature[k]):
                replacements[src[i]].add(signature[k])
            if (tag == "insert" and i < len(src) and symbol(src[i]) and l-k in (2, 4)
                    and all(symbol(t) for t in signature[k:l:2])
                    and all(t == "." for t in signature[k+1:l:2])):
                replacements[src[i]].add("".join(signature[k:l]) + src[i])
    mapping = {x: next(iter(vals)) for x, vals in replacements.items() if len(vals) == 1 and x not in vals}
    return rename_in_body(proof.body, mapping)


def rename_in_body(body, mapping):
    if not mapping or any(s in body for s in ('/-', '--', '"', '`', '«', "'\\", " '")):
        return None
    def rename(m):
        word = m[0]
        repl = mapping.get(word, word)
        if "." in repl and m.start() and body[m.start()-1] == ".":
            return word
        return repl
    text = re.sub(r"[\w']+", rename, body)
    return text if text != body else None


def helper_names(text, by_type):
    """A renamed lemma often breaks later proofs whose own statements did not change."""
    current = defaultdict(list)
    existing = set()
    for h, sig, _, _ in declarations(text, holes=True):
        short = h["name"].split(".")[-1]
        current[sig].append(short)
        existing.add(short)
    matches = defaultdict(lambda: defaultdict(set))
    for signature, names in current.items():
        if len(names) != 1:
            continue
        old = by_type.get(signature, ())
        if len(old) > 24:
            continue
        freq = Counter(p.file for p in old)
        for p in old:
            if freq[p.file] == 1 and p.name not in existing:
                matches[p.file][p.name].add(names[0])
    return {f: {k: next(iter(v)) for k, v in changes.items() if len(v) == 1}
            for f, changes in matches.items()}


@lru_cache(maxsize=2)
def index(files):
    by_name, by_type, similar = defaultdict(list), defaultdict(list), defaultdict(list)
    for file, expected in files:
        source = file.read_text("utf-8-sig")
        if stamp(file) != expected:
            raise ValueError(f"Source changed while indexing {file}")
        cursor, line = 0, 1
        for head, signature, _, body in declarations(source):
            key = head["name"].split(".")[-1]
            if not key or len(body) > 32768:
                continue
            line += source.count("\n", cursor, head.start())
            cursor = head.start()
            item = Proof(file, line, key, signature, body)
            by_name[key].append(item)
            if len(signature) >= 5:
                by_type[signature].append(item)
            if 8 <= len(signature) <= 500:
                similar[shape(signature)].append(item)
    return by_name, by_type, similar


# Only the short-lived migration process publishes a snapshot. Its parent
# independently checks every input hash before and after the entire run.
_snapshots = {}
_snapshot_lock = threading.Lock()


@contextmanager
def prepared(folder):
    """Scan a large donor tree once across all worker threads and target files."""
    folder = folder.resolve()
    files = tuple((p, stamp(p)) for p in sources(folder))
    if not files:
        raise ValueError("Expected a prior version with Lean sources")
    data = (frozenset(p for p, _ in files), index(files))
    with _snapshot_lock:
        if folder in _snapshots:
            raise ValueError("A donor snapshot is already active")
        _snapshots[folder] = data
    try:
        yield
    finally:
        with _snapshot_lock:
            del _snapshots[folder]


def propose(donor, target, body, ranges):
    """Query only Lean-reported ranges, and only whole empty proof bodies."""
    target = target.resolve()
    folder = Path(donor).resolve()
    snapshot = _snapshots.get(folder)
    if snapshot and target not in snapshot[0]:
        by_name, by_type, similar = snapshot[1]
    else:
        files = tuple((p, stamp(p)) for p in sources(folder) if p != target)
        if not files:
            raise ValueError("No Lean donors outside the target module")
        by_name, by_type, similar = index(files)
    renames = helper_names(body, by_type)
    raw = body.encode()
    # Lean reports UTF-8 bytes. Convert the header offsets once, without
    # decoding the whole prefix again at each hole in a long source file.
    ends, names = [], []
    byte, cursor = 0, 0
    for head in DECL.finditer(body):
        byte += len(body[cursor:head.end()].encode())
        cursor = head.end()
        ends.append(byte)
        names.append(head["name"].split(".")[-1])
    todo = {}
    for i, (a, b) in ranges:
        if not HOLE.fullmatch(raw[a:b].decode()):
            continue
        j = bisect_right(ends, a) - 1
        if j >= 0:
            signature = raw[ends[j]:a].decode().rstrip()
            if signature.endswith(":="):
                todo[i] = names[j], tuple(WORD.findall(signature[:-2]))
    # Multiple matching declarations in the same old module are useful evidence
    # when common local names such as "step" occur in many namespaces.
    overlap = Counter(p.file for key, sig in todo.values() for p in by_name.get(key, ())
                      if p.signature == sig)
    choices = {}
    for i, (key, sig) in todo.items():
        found = set(by_name.get(key, ())).union(by_type.get(sig, ()))
        def rank(item):
            common = len(set(item.signature).intersection(sig))
            return (item.signature != sig, item.name != key, -overlap[item.file],
                    -common / max(1, len(set(item.signature).union(sig))),
                    item.file.name != target.name, str(item.file), item.line)
        options = {}
        def related(item):
            # Common short names alone can match many unrelated theorems.
            # Preserve structural matches and evidence from the rest of this module.
            return (item.file.name == target.name or overlap[item.file] or
                    shape(item.signature) == shape(sig) or
                    3 * len(set(item.signature).intersection(sig)) >= len(set(item.signature).union(sig)))
        original = sorted(filter(related, found), key=rank)
        for item in original:
            options.setdefault(item.body, dict(file=str(item.file), line=item.line,
                                               exact=item.name == key and item.signature == sig))
            if len(options) == 4:
                break
        # Spend at most two more checks on renamed helpers and structural matches.
        for item in original[:2]:
            mapping = renames.get(item.file)
            if mapping and (updated := rename_in_body(item.body, mapping)):
                options.setdefault(updated, dict(file=str(item.file), line=item.line, adapted=True))
        extra = similar.get(shape(sig), ())
        if len(extra) > 24:
            extra = ()
        for item in (original[:4] + sorted(set(extra) - found, key=rank)):
            if len(options) >= 6:
                break
            rewritten = adapt(item, sig)
            if rewritten or item not in found:
                options.setdefault(rewritten or item.body, dict(file=str(item.file), line=item.line,
                                                              adapted=bool(rewritten)))
        if options:
            choices[i] = options
    return choices
