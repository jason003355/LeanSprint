"""Rank earlier project statements and link to their source without reading later proofs as hints."""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from dataclasses import dataclass
from math import log
from pathlib import Path
import re

from batch import header, name
from transfer import TOKEN

DECL = re.compile(
    r"(?m)^(?P<prefix>(?:(?:@\[[^\n]*?\]|protected|public|private|noncomputable|unsafe)[ \t]+)*)"
    r"(?P<kind>namespace|section|end|theorem|lemma)\b(?:[ \t]+(?P<name>[\w']+(?:\.[\w']+)*))?")
EDGE = re.compile(r"(?m)^\S")
SYMBOLS = re.compile(r"[\w']+")
STOP = set("theorem lemma Prop Type Sort fun let have then else match with do by false true Nat Real".split())


def words(s):
    out = set()
    for word in SYMBOLS.findall(s):
        if len(word) < 2 or word in STOP or word.isdigit():
            continue
        out.add(word)
        if "_" in word:
            out.update("/"+t for t in word.split("_") if len(t) > 1)
    return out


@dataclass
class Statement:
    module: str
    line: int
    name: str
    statement: str
    terms: set
    label: set
    private: bool
    last: int


DELIMITER = re.compile(r'--[^\n]*|/-|"(?:[^"\\]|\\.)*"')
BLOCK = re.compile(r"/-|-/")


def without_comments(text):
    """Keep line numbers. Exclude nested block comments and multiline literals from lookup."""
    chunks = []
    offset = 0
    while m := DELIMITER.search(text, offset):
        chunks.append(text[offset:m.start()])
        offset = m.end()
        if m[0] == "/-":
            depth = 1
            while depth:
                token = BLOCK.search(text, offset)
                if not token:
                    offset = len(text)
                    break
                offset = token.end()
                depth += 1 if token[0] == "/-" else -1
        if m[0].startswith('"') and "\n" not in m[0]:
            chunks.append(m[0])
        else:
            chunks.append(" " + "\n"*text.count("\n", m.start(), offset))
    chunks.append(text[offset:])
    return "".join(chunks)


def headings(text):
    # Approximate namespace and visibility for search only. All extracted
    # signatures are labeled as source excerpts and keep their line numbers.
    stack = []
    prev, line = 0, 1
    for h in DECL.finditer(text):
        line += text.count("\n", prev, h.start())
        prev = h.start()
        k, word = h["kind"], h["name"]
        if k in ("namespace", "section"):
            stack.append(word if word and k == "namespace" else "")
        elif k == "end":
            if stack:
                stack.pop()
        elif word:
            ns = ".".join(t for t in stack if t)
            full = ns + "." + word if ns else word
            stop = EDGE.search(text, h.end())
            end = stop.start() if stop else len(text)
            last = line + text.count("\n", h.start(), end) - int(bool(stop))
            yield h, line, full, end, last


def statements(module, text):
    for h, line, full, end, last in headings(text):
        depth = 0
        for token in TOKEN.finditer(text, h.end(), min(end, h.end()+3200)):
            val = token[0]
            if not depth and val in ("let", "letI", "where", "have", "haveI"):
                break
            if val in "([{⦃⟨":
                depth += 1
            elif val in ")]}⦄⟩":
                depth -= 1
            elif val == ":=" and not depth:
                sig = " ".join(text[h.end():token.start()].split())
                yield Statement(module, line, full, sig, words(sig), words(h["name"].rsplit(".", 1)[-1]),
                                "private" in h["prefix"].split(), last)
                break


class Sources:
    """One in-memory lexical index for the local import closures of an agent request."""
    def __init__(self, *roots):
        self.roots = tuple(dict.fromkeys(root.resolve() for root in roots))
        self.distances = {}
        self.nodes = {}
        self.code = {}
        self.inv = defaultdict(list)
        self.records = []

    def read(self, mod):
        if mod in self.nodes:
            return self.nodes[mod]
        for root in self.roots:
            path = root / Path(*name(mod).split(".")).with_suffix(".lean")
            if path.is_file() and path.resolve().is_relative_to(root):
                break
        else:
            self.nodes[mod] = ([], [])
            return self.nodes[mod]
        src = path.read_text("utf-8-sig")
        deps = [n for n, _ in header(src, path)[1]]
        ids = []
        self.code[mod] = without_comments(src)
        for item in statements(mod, self.code[mod]):
            idx = len(self.records)
            self.records.append(item)
            ids.append(idx)
            for word in item.terms | item.label:
                self.inv[word].append(idx)
        self.nodes[mod] = deps, ids
        return deps, ids

    def candidates(self, mod):
        if mod in self.distances:
            return self.distances[mod]
        distance = {mod: 0}
        queue = deque([mod])
        count = 0
        while queue:
            here = queue.popleft()
            deps, indices = self.read(here)
            if here != mod:
                count += sum(not self.records[i].private for i in indices)
            for d in deps:
                if d not in distance:
                    distance[d] = distance[here]+1
                    queue.append(d)
        self.distances[mod] = distance, count
        return distance, count

    def locate(self, mod, line):
        return next((self.records[i] for i in reversed(self.read(mod)[1])
                     if self.records[i].line <= line <= self.records[i].last), None)

    def rank(self, mod, line, goal, *, limit=8, blocked=()):
        current = self.locate(mod, line)
        if current is None or limit <= 0:
            return []
        distance, n = self.candidates(mod)
        local = self.read(mod)[1]
        active = words(goal.split("⊢")[-1])
        hypotheses = words(goal)
        scores = Counter()

        def eligible(r):
            if r.module == mod:
                return r.line < current.line
            return r.module in distance and not r.private

        for i in local:
            r = self.records[i]
            if r.line < current.line:
                n += 1
                scores[i] += 10/(1+(current.line-r.line)/40)
        for tok in sorted(current.terms | current.label | hypotheses):
            matches = [i for i in self.inv[tok] if eligible(self.records[i])]
            weight = log(1+n/(1+len(matches)))
            amp = max(1.9 if tok in current.label else 0, 1.5 if tok in active else 0,
                      1 if tok in current.terms else 0, 0.4)
            for i in matches:
                r = self.records[i]
                scores[i] += weight*amp*(1.1 if tok in r.label else 1)
        for i in scores:
            r = self.records[i]
            d = distance[r.module]
            scores[i] *= (1+0.8/(1+d)) * 20/(18+len(r.terms))
        ranked = []
        for i in sorted(scores, key=lambda j: (-scores[j], self.records[j].name)):
            r = self.records[i]
            if r.name in blocked:
                continue
            ranked.append(r)
            if len(ranked) == limit:
                break
        return ranked

    def combine(self, mod, pos, fact_table, count):
        """Preserve elaborated definitions and add local statements within the same fact budget."""
        candidates = [fact_table[k] for k in pos.get("facts", [])]
        checked = {item["name"]: item for item in candidates}
        merged = {item["name"]: item for item in candidates[:count//2]}
        for r in self.rank(mod, pos["line"], pos["goal"], limit=count, blocked=merged):
            if len(merged) >= count:
                break
            if r.name in checked:
                merged[r.name] = checked[r.name]
            else:
                excerpt = r.statement if len(r.statement) <= 420 else r.statement[:419] + "…"
                merged[r.name] = dict(name=r.name, signature=excerpt, module=r.module, line=r.line)
        for item in candidates:
            if len(merged) >= count:
                break
            merged.setdefault(item["name"], item)
        return list(merged.values())


NAMED = re.compile(
    r"(?:Invalid field|Unknown (?:constant|identifier)|for function|failed to unfold|"
    r"Invalid projection, the term)\s+[\x60']([\w.']+)\x60|in the application\n\s*@?([\w.']+)")
GENERIC = {"intro", "mk", "trans", "left", "right", "le", "mpr", "mp", "elim", "symm",
           "rfl", "refl", "app", "eq", "congrArg", "fun", "id", "false", "this"}


def symbol(error):
    """Extract the callee in familiar Lean diagnostics. Absence is a normal result."""
    for m in NAMED.finditer(error):
        name = (m[1] or m[2]).strip(".")
        if name in ("Eventually.of_forall", "And.intro", "Or.inl", "Or.inr", "Exists.intro"):
            term = re.search(r"argument\n\s*([\w.']+)", error)
            if term:
                name = term[1]
        base = name.rsplit(".", 1)[-1]
        if base not in GENERIC and len(base) >= 3 and base[0].isalpha():
            return name


def evidence(sources, module, line, body, detail):
    """Suggest the nearest statement and up to two earlier uses of the named symbol."""
    target = symbol(detail["error"])
    if not target:
        return []
    name = target.rsplit(".", 1)[-1]
    current = sources.locate(module, line)
    if not current:
        return []
    scope, _ = sources.candidates(module)
    ids = sources.inv.get(name, ())
    matches, prefix = [], current.name.split(".")

    def affinity(full):
        length = 0
        for a, b in zip(prefix, full.split(".")):
            if a != b:
                break
            length += 1
        return length

    for i in ids:
        r = sources.records[i]
        if r.name.rsplit(".", 1)[-1] != name:
            continue
        if r.module == module and r.line >= current.line:
            continue
        if r.module not in scope or (r.module != module and r.private):
            continue
        score = (30 if r.name.endswith("." + target) or r.name == target else 0) + len(
            current.terms & r.terms) + 6/(1+scope[r.module]) + 3*affinity(r.name)
        matches.append((score, r))
    found = []
    if matches:
        r = max(matches, key=lambda m: m[0])[1]
        found.append(dict(module=r.module, line=r.line, name=r.name, signature=r.statement[:380]))
    search = re.compile(r"(?<![\w'])"+re.escape(name)+r"(?![\w'])")
    focus = body.split("\n")[detail["body_line"]-1] if "body_line" in detail else ""
    context = words(focus)
    uses = []
    for mod, d in scope.items():
        raw = sources.code.get(mod, "")
        if name not in raw:
            continue
        for m in search.finditer(raw):
            j = raw.count("\n", 0, m.start()) + 1
            if mod == module and j >= current.line:
                break
            start = raw.rfind("\n", 0, m.start()) + 1
            end = raw.find("\n", m.end())
            text = raw[start:end if end != -1 else None]
            if not text.startswith((" ", "\t")) or text.strip() == focus.strip():
                continue
            tokens = words(text)
            if name not in tokens or ('"' in text and not search.search(DELIMITER.sub(" ", text))):
                continue
            score = 3*len(context & tokens) + 10/(1+d) + len(current.terms & tokens)
            if "." in target and target in text:
                score += 3
            if "." + name in text:
                score += 1.5
            if owner := sources.locate(mod, j):
                if mod != module and owner.private:
                    continue
                score += 1.8*affinity(owner.name)
            code = text.strip()[:280]
            uses.append((score, code, mod, j))
    picked = set()
    for _, example, mod, j in sorted(uses, reverse=True):
        if example in picked:
            continue
        picked.add(example)
        found.append(dict(module=mod, line=j, example=example))
        if len(picked) == 2:
            break
    return found
