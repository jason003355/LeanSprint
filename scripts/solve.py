"""Bounded proof search at actual Lean tactic holes, never on text matches alone."""
from __future__ import annotations

from bisect import bisect_right
import hashlib
from itertools import combinations
import os
from pathlib import Path
import re
import stat
import tempfile

DEFAULTS = ("rfl", "assumption", "trivial", "simp", "simp [*]", "omega", "norm_num",
            "ring", "positivity", "linarith", "nlinarith", "grind", "simp_all",
            "(apply le_of_eq; field_simp; ring)")


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def tactics(values):
    if not isinstance(values, list) or len(values) > 16:
        raise ValueError("Expected at most 16 single-line tactics")
    if any(not isinstance(t, str) or not t.strip() or "\n" in t or "\r" in t for t in values):
        raise ValueError("Expected nonempty single-line tactics")
    return list(dict.fromkeys(t.strip() for t in values))


def query(job, lanes):
    args = job.args
    if len(args["modules"]) != 1:
        raise ValueError("Solve needs one module")
    _, _, _, path, _ = job.batch.files[args["modules"][0]]
    merged = {n: i for i, (p, n) in job.mapping.items() if p == path}
    if not merged:
        raise ValueError("Expected a module body")
    limit, budget = args.get("limit", 64), args.get("budget", 30000)
    if limit == "all":
        # A distinct Lean site has a distinct source position. The source
        # itself bounds the full project scan, including several holes per line.
        limit = max(1, len(job.source))
    if type(limit) is not int or limit < 1:
        raise ValueError("Use a positive site limit")
    if type(budget) is not int or not 1 <= budget <= 200000:
        raise ValueError("Use 1 to 200000 Lean heartbeats per trial")
    supplied = tactics(args.get("tactics", []))
    fix = args.get("fix", False)
    if type(fix) is not bool:
        raise ValueError("Expected a boolean for fix")
    only = args.get("only", False)
    if type(only) is not bool:
        raise ValueError("Expected a boolean for only")
    has_plan = args.get("plan") is not None
    if only and args.get("donor") is not None:
        raise ValueError("Use either a proof donor or explicit hints only")
    split = args.get("split", False)
    if type(split) is not bool or (split and only):
        raise ValueError("Choose either guided splitting or explicit tactics only")
    codes = supplied if only else list(dict.fromkeys([*supplied, *DEFAULTS]))
    hints = args.get("hints", [])
    if not isinstance(hints, list):
        raise ValueError("Expected a list of hints")
    positions = []
    for h in hints:
        if not isinstance(h, dict):
            raise ValueError("A hint needs line and tactics")
        line, col = h.get("line"), h.get("column", 0)
        choices = tactics(h.get("tactics"))
        if (type(line) is not int or line not in merged or
                type(col) is not int or col < 0 or not choices):
            raise ValueError("Give hints at original body lines with optional one-based columns")
        positions.append(dict(line=merged[line], column=col, tactics=choices))
    if not codes and not positions and not has_plan:
        raise ValueError("Give --only at least one tactic, positional hint or proof plan")
    return dict(firstLine=min(merged.values()), lastLine=max(merged.values()),
                lanes=min(lanes, limit), limit=limit, budget=budget, hints=positions, tactics=codes, transferred=[],
                guided=not only, split=split, fix=fix, outline=False)


def transfer_sites(job, edits):
    """Positions of the original placeholders covered by checked whole proofs."""
    _, _, _, path, _ = job.batch.files[job.args["modules"][0]]
    merged = {n: i for i, (p, n) in job.mapping.items() if p == path}
    sites = []
    for e in edits:
        hole = re.fullmatch(r"(by\s+)?(?:sorry|admit)", e["original"])
        if not hole:
            raise ValueError("A donor can replace only a whole empty proof")
        prefix = hole[1] or ""
        offset = prefix.count("\n")
        col = (1 if offset else e["column"]) + len(prefix.rsplit("\n", 1)[-1])
        sites.append((merged[e["line"] + offset], col))
    return sites


def search(exchange, slot, row, request):
    """Retry only sites whose hints changed, on one exact draft snapshot."""
    recipe = {k: v for k, v in request.items() if k not in ("hints", "transferred")}
    transferred = frozenset(request["transferred"])
    previous = row.get("_search")
    known = []
    if previous and previous[0] == recipe:
        _, earlier, last, old = previous
        def local(hints, item):
            return [h["tactics"] for h in hints if h["line"] == item["line"] and
                    h["column"] in (0, item["column"])]
        if old <= transferred:
            known = [r for r in last["results"] if (r["line"], r["column"]) not in transferred
                     and local(earlier, r) == local(request["hints"], r)]
        if old == transferred and len(known) == len(last["results"]):
            return last, len(known), 0
    omit = [(r["line"], r["column"]) for r in known]
    data = exchange(dict(slot=slot, cached=omit, **request))
    if "error" in data:
        return data, 0, 0
    trials = sum(r["attempts"] for r in data["results"])
    data["results"].extend(known)
    row["_search"] = recipe, request["hints"], data, transferred
    return data, len(known), trials


def simp_variants(tactic):
    """Keep the original first. A closing simp can still fail the file's unused-argument linter."""
    yield tactic
    m = re.match(r"\(?simp \[((?:[\w.']+, ){2,3})\*\]", tactic)
    if not m:
        return
    names = m[1][:-2].split(", ")
    for count in range(len(names)-1, 0, -1):
        for keep in combinations(names, count):
            yield tactic[:m.start(1)] + ", ".join(keep) + ", " + tactic[m.end(1):]


def checked_holes(exchange, slot, row, source):
    """Index only entire empty theorem bodies, using Lean syntax ranges."""
    from transfer import HOLE
    if "_holes" not in row:
        if "_ranges" not in row:
            row["_ranges"] = exchange(dict(indexSlot=slot))
        raw = source.encode()
        starts = [0, *(m.end() for m in re.finditer(b"\n", raw))]
        holes = {}
        for i, (a, b) in row["_ranges"]:
            text = raw[a:b].decode()
            if HOLE.fullmatch(text):
                pos = b-5  # sorry and admit are both five ASCII bytes.
                line = bisect_right(starts, pos)
                col = len(raw[starts[line-1]:pos].decode())+1
                holes[line, col] = i, text[:-5]
        row["_holes"] = holes
    return row["_holes"]


def validate_bodies(job, exchange, slot, row, reply, lanes):
    """Run command elaboration, including linters, before keeping a proposed whole proof.

    The original draft remains the common parent. Partial tactic snippets have
    no independent declaration and continue to require a complete preflight.
    """
    fresh = [r for r in reply["results"] if r["selected"] and not r.get("_checked")]
    if not fresh:
        return 0
    holes = checked_holes(exchange, slot, row, job.source)
    checks = {}
    requests = []
    for r in fresh:
        match = holes.get((r["line"], r["column"]))
        if match is None:
            continue
        index, before = match
        candidates = [r["selected"]] if job.args.get("only") else list(simp_variants(r["selected"]))
        checks[index] = r, candidates
        requests.append(dict(index=index, budgets=[], advise=False, bodies=[
            before + ("(by " + t + ")" if r["term"] else t) for t in candidates]))
    if not requests:
        return 0
    from iterate import check_proposals
    answers = check_proposals(exchange, slot, lanes, requests)
    tried = 0
    for a in answers:
        r, candidates = checks[a["index"]]
        if "choice" in a:
            tried += a["choice"] + 1
            r["selected"] = candidates[a["choice"]]
            r["_checked"] = True
        else:
            tried += len(candidates)
            r["goal"] = "\n".join(a["errors"][:2])
            r["selected"] = None
    return tried


def substitutions(job, request, reply, transferred=()):
    """Convert verified source coordinates back to the requested module, right to left."""
    _, _, _, path, body = job.batch.files[job.args["modules"][0]]
    return selections(job.source, job.mapping, path, body, request, reply, transferred)


def repair_sites(rows):
    """Lean can flag both a failing outer tactic and a tactic inside its term."""
    kept, stack = [], []
    for r in sorted(rows, key=lambda item: (item["line"], item["column"])):
        line, start = r["line"], r["column"]
        end = start + r["width"]
        while stack and (stack[-1]["line"] != line or
                         stack[-1]["column"] + stack[-1]["width"] <= start):
            stack.pop()
        if stack:
            outer = stack[-1]
            if start == outer["column"] or end > outer["column"] + outer["width"]:
                raise ValueError("Expected disjoint or nested tactic positions")
            if outer["selected"] is not None:
                continue
            # Keep the error closest to its cause unless Lean has a replacement
            # for the whole outer tactic. The combined source still gets checked.
            if kept and kept[-1] is outer:
                kept.pop()
        stack.append(r)
        kept.append(r)
    return kept


def selections(merged_source, mapping, path, body, request, reply, transferred=()):
    rows = reply["results"]
    if len(rows) != min(reply["sites"], request["limit"]):
        raise ValueError("Unexpected number of proof positions")
    skipped = reply["sites"] - len(rows)
    if request["fix"]:
        rows = repair_sites(rows)
    source = merged_source.split("\n")
    seen, edits, pending, facts = set(), [], [], {}
    next_column = {}
    for r in sorted(rows, key=lambda row: (row["line"], row["column"]), reverse=True):
        i, col = r["line"], r["column"]
        if type(i) is not int or type(col) is not int or i not in mapping or col < 1:
            raise ValueError("Invalid source position from Lean")
        p, n = mapping[i]
        width = r["width"]
        text = source[i-1]
        if (p != path or (i, col) in seen or type(width) is not int or width < 1
                or col-1+width > min(len(text), next_column.get(i, len(text)))):
            raise ValueError("Expected disjoint tactic positions in the selected module")
        token = text[col-1:col-1+width]
        next_column[i] = col-1
        seen.add((i, col))
        if token not in ("sorry", "admit"):
            if not request["fix"]:
                raise ValueError("Expected a tactic placeholder")
            tail = text[col-1+width:].lstrip()
            if (tail and not re.fullmatch(r"[)\]⟩]*\s*(?:--.*)?", tail)) or any(
                    s in token for s in ("--", "/-", ";")):
                pending.append(dict(line=n, column=col, goal="Expected a final single-line tactic",
                                    attempts=r["attempts"]))
                continue
        selected = r["selected"]
        if selected is None:
            indices = [facts.setdefault((name, text), len(facts)) for name, text in r.get("facts", [])]
            pending.append(dict(line=n, column=col, goal=r["goal"], attempts=r["attempts"],
                                relevant=r["relevant"], refinement=r["refinement"], facts=indices))
            continue
        derived = request["guided"] and re.fullmatch(
            r"(?:simp \[(?:[\w.']+, ){1,3}\*\]|linarith \[[^\r\n]{1,1500}\])", selected)
        resolved = ((request["guided"] or "exact?" in request["tactics"] or any(
            h["line"] == i and h["column"] in (0, col) and "exact?" in h["tactics"]
            for h in request["hints"])) and re.fullmatch(r"exact [^\r\n]{1,900}", selected))
        composed = request["split"] and re.fullmatch(
            r"\((?:intros|constructor|refine ⟨[\w']+, \?_⟩|apply [\w.']+|"
            r"\((?:intro [\w' ]+; )?refine ⟨[^\r\n]{1,180}, \?_⟩\)|"
            r"simp \[(?:[\w.']+, ){1,3}\*\]|ext)(?:; (?:rfl|assumption|simp_all|omega|ring|linarith)){1,4}\)",
            selected)
        if not derived and not resolved and not composed and selected not in request["tactics"] and not any(
                h["line"] == i and h["column"] in (0, col) and selected in h["tactics"]
                for h in request["hints"]):
            raise ValueError("Unexpected tactic returned by Lean")
        if r["term"]:
            selected = "(by " + selected + ")"
        source[i-1] = text[:col-1] + selected + text[col-1+width:]
        edit = dict(line=n, column=col, original=token, tactic=selected)
        if r.get("_checked"):
            edit["body"] = selected if r["term"] else "by " + selected
        edits.append(edit)
    all_edits = sorted([*transferred, *edits], key=lambda e: (e["line"], e["column"]))
    info = dict(path=str(path), source_sha256=digest(body), sites=len(rows) + skipped + len(transferred),
                remaining=len(rows) + skipped - len(edits), edits=all_edits, pending=pending[::-1],
                facts=[dict(name=n, signature=t) for n, t in facts],
                skipped=skipped)
    if transferred:
        merged = {n: i for i, (p, n) in mapping.items() if p == path}
        return rewrite(merged_source, [dict(e, line=merged[e["line"]]) for e in all_edits]), info
    return "\n".join(source), info


def rewrite(text, edits):
    lines = text.split("\n")
    offsets = [0]
    for s in lines:
        offsets.append(offsets[-1]+len(s)+1)
    cursor, chunks = 0, []
    for edit in edits:
        i, offset = edit["line"] - 1, edit["column"] - 1
        pieces = edit["original"].split("\n")
        start = offsets[i] + offset
        end = offsets[i+len(pieces)-1] + len(pieces[-1]) + (offset if len(pieces) == 1 else 0)
        if start < cursor or text[start:end].replace("\r\n", "\n") != edit["original"]:
            raise ValueError("Stale edit location")
        sep = "\r\n" if lines[i].endswith("\r") else "\n"
        chunks.extend((text[cursor:start], edit["tactic"].replace("\n", sep)))
        cursor = end
    return "".join([*chunks, text[cursor:]])


def apply_checked(result):
    """Explicit CLI opt-in for a successful full preflight on an unchanged local file."""
    if not (result.get("ok") and not result.get("local") and result.get("mode") in ("solve", "combine") and
            result.get("scope") == "full_preflight" and result.get("remaining") == 0):
        raise ValueError("Only a complete solution can be saved")
    if not result["edits"]:
        return False
    path = Path(result["path"])
    if (path.suffix != ".lean" or path.is_symlink() or
            not path.resolve().is_relative_to(Path.cwd().resolve())):
        raise ValueError("Save only regular project-local Lean files")
    before = path.read_bytes()
    text = before.decode("utf-8-sig").replace("\r\n", "\n")
    if digest(text) != result["source_sha256"]:
        raise ValueError("Source changed after search. Run solve again.")
    encoding = "utf-8-sig" if before.startswith(b"\xef\xbb\xbf") else "utf-8"
    after = rewrite(before.decode("utf-8-sig"), result["edits"]).encode(encoding)
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".leansprint-", delete=False) as tmp:
        staged = Path(tmp.name)
        try:
            tmp.write(after)
            tmp.close()
            staged.chmod(stat.S_IMODE(path.stat().st_mode))
            if path.is_symlink() or path.read_bytes() != before:
                raise ValueError("File changed while saving")
            os.replace(staged, path)
        finally:
            tmp.close()
            staged.unlink(missing_ok=True)
    return True
