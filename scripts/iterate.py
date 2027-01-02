"""Locate proof replacements in the byte ranges supplied by Lean's parser."""
from __future__ import annotations

from bisect import bisect_right
import re

from batch import ALLOWED

# Limit one exchange, not the size of the file or of the agent's plan.
CHUNK = 256


def edits(before, after, ranges, allowed, limit=64):
    """Match every byte outside theorem bodies. Discard the entire plan on a miss."""
    if not ranges:
        return None
    old, new = before.encode(), after.encode()
    cursor = ranges[0][1][0]
    if not new.startswith(old[:cursor]):
        return None
    changes, offsets = [], {}
    for n, (index, (start, stop)) in enumerate(ranges):
        if not 0 <= start < stop <= len(old):
            return None
        if n + 1 < len(ranges):
            anchor = old[stop:ranges[n+1][1][0]]
            if not anchor.strip():
                return None
            end = new.find(anchor, cursor)
        else:
            anchor = old[stop:]
            if not new.endswith(anchor):
                return None
            end = len(new) - len(anchor)
        if end <= cursor:
            return None
        replacement = new[cursor:end]
        if replacement != old[start:stop]:
            line = old.count(b"\n", 0, start) + 1
            new_line = new.count(b"\n", 0, cursor) + 1
            if new_line not in allowed or len(changes) >= limit:
                return None
            offsets[index] = new_line - line
            changes.append(dict(index=index, body=replacement.decode("utf-8")))
        cursor = end + len(anchor)
    if cursor != len(new) or not changes:
        return None
    return changes, offsets


def add_plans(plans, choices, ranges, source, *, checked=False):
    """Only a read-only plan on a checked snapshot may select a finished proof."""
    from transfer import HOLE
    if not isinstance(plans, dict) or not plans:
        raise ValueError("Map one or more line numbers to proof bodies")
    lines = {}
    starts = [0, *(m.end() for m in re.finditer(b"\n", source))]
    for i, (a, b) in ranges:
        if checked or HOLE.fullmatch(source[a:b].decode()):
            for n in range(bisect_right(starts, a), bisect_right(starts, b-1)+1):
                lines.setdefault(str(n), []).append(i)
    seen = set()
    for line, items in plans.items():
        match = lines.get(line, [])
        if len(match) != 1 or match[0] in seen:
            kind = "checked" if checked else "empty"
            raise ValueError(f"Line {line} must select one distinct {kind} theorem body")
        index = match[0]
        seen.add(index)
        if isinstance(items, str):
            items = [items]
        if (not isinstance(items, list) or not 1 <= len(items) <= 16 or
                any(not isinstance(s, str) or not s.strip() or len(s) > 32768 for s in items)):
            raise ValueError(f"Give 1–16 complete proof bodies for line {line}")
        manual = {s.replace("\r\n", "\n").strip(): dict(plan=line, choice=k)
                  for k, s in enumerate(items, 1)}
        for term, origin in choices.get(index, {}).items():
            manual.setdefault(term, origin)
        choices[index] = manual


def complete_plans(choices, ranges, raw, delta, exchange, slot, row, query):
    """Try every proposed proof outline in its original Lean command context.

    Stack the source coordinates of separate branches, never the environments.
    One exchange can fill holes in several alternatives to the same theorem.
    The following merge still checks each completed body as a declaration.
    """
    from solve import selections
    tasks, lines, branches = {}, [], []
    starts = [0, *(m.end() for m in re.finditer(b"\n", raw))]
    previous = row.get("_outlines", {})
    known = {}
    for i, bodies in choices.items():
        for text, origin in bodies.items():
            if "plan" not in origin or not (query["fix"] or "sorry" in text or "admit" in text):
                continue
            key = i, text, query["fix"], query["budget"], tuple(query["tactics"])
            if key in previous:
                known[key] = previous[key]
                continue
            pos = ranges[i][0]
            line = bisect_right(starts, pos) + delta
            indent = len(raw[raw.rfind(b"\n", 0, pos)+1:pos].decode())
            start = len(lines)
            lines.extend((" " * indent + text).split("\n"))
            tasks[key] = start, len(lines), indent
            branches.append(dict(edit=dict(index=i, body=text), delta=start+1-line))
    trials = 0
    if branches:
        # Each branch has its own environment but uses global, non-overlapping
        # line coordinates on this one draft. Keep those stable across chunks.
        request = dict(query, hints=[], transferred=[], cached=[], firstLine=1, lastLine=len(lines),
                       limit=sum(len(s)+1 for s in lines), outline=True)
        by_line = {}
        for i in range(0, len(branches), CHUNK):
            reply = exchange(dict(request, slot=slot, isolate=branches[i:i+CHUNK]))
            if "error" in reply:
                raise ValueError(reply["error"])
            if reply["sites"] != len(reply["results"]):
                raise ValueError("Incomplete outline search")
            for r in reply["results"]:
                by_line.setdefault(r["line"], []).append(r)
                trials += r["attempts"]
        for key, (start, stop, indent) in tasks.items():
            rows = [dict(r, line=i-start) for i in range(start+1, stop+1) for r in by_line.get(i, ())]
            src = "\n".join(lines[start:stop])
            mapping = {n: ("outline", n) for n in range(1, stop-start+1)}
            text, info = selections(src, mapping, "outline", src, request, dict(results=rows, sites=len(rows)))
            # An agent can reuse the partially filled plan verbatim in its next
            # round. This is a suggestion, never a publishable theorem body.
            partial = text[indent:]
            detail = dict(filled=len(info["edits"]), pending=info["pending"], facts=info["facts"])
            if info["pending"]:
                detail["draft"] = partial
            known[key] = partial, detail
    row["_outlines"] = known
    attempts = []
    for i, bodies in list(choices.items()):
        prepared = {}
        for text, origin in bodies.items():
            key = i, text, query["fix"], query["budget"], tuple(query["tactics"])
            if key in known:
                text, info = known[key]
                attempts.append(dict(origin, **info, reused=key in previous))
                origin = dict(origin, filled=info["filled"])
            prepared.setdefault(text, origin)
        choices[i] = prepared
    return trials, attempts


def diagnostic_edit(kind, old, text):
    """Construct an edit from a specific Lean diagnostic, never from a guessed name."""
    if not old or any(s in old for s in ('"', "--", "/-", "-/", "«", "»", "\r")):
        return None
    ident = r"[\w']+(?:\.[\w']+)*"
    if kind == "deprecatedName":
        match = re.fullmatch(r"\x60(" + ident + r")\x60 has been deprecated: Use \x60(" +
                             ident + r")\x60 instead\.?", text.strip())
        if not match or not re.fullmatch(ident, old):
            return None
        source, dest = match.groups()
        if source == old:
            return dest
        prefix = source.removesuffix(old)
        if source.endswith("." + old) and dest.startswith(prefix):
            return dest[len(prefix):]
    if kind == "sequence" and old == "<;>" and text == ";":
        return ";"
    if kind == "linter.unnecessarySimpa" and old.startswith("simpa") and "\n" not in old:
        if re.match(r"simpa(?:\s|$)", old) and text == "simp" + old[5:]:
            return text
    if kind == "simpaMismatch" and not text:
        # Use Lean's stronger definitional-equality check only for this exact
        # failing simpa. Do not rewrite proof arguments or existing using!.
        m = re.match(r"simpa\s+(?:only\s+)?(?:\[[^\[\]\n]*\]\s+)?using(?=\s)", old)
        if m:
            return old[:m.end()] + "!" + old[m.end():]
    if kind == "argumentMismatch" and re.fullmatch(r"[\w']+", old):
        # Insert a typed interval-membership introduction. No term from the
        # printed diagnostic is ever spliced into the Lean source.
        m = re.fullmatch(r"Application type mismatch: The argument\s+(\S+)\s+has type\s+(.+?)"
                         r"\s+but is expected to have type\s+(.+?)\s+∈ Set\.(Ioi|Iio|Ici|Iic) [^\n]+"
                         r"\s+in the application\s+.+", text.strip(), re.S)
        if m and m[1] == old:
            op = "<" if m[4] in ("Ioi", "Iio") else "≤"
            if " " + op + " " in m[2]:
                return "(Set.mem_" + m[4] + ".mpr " + old + ")"
    return None


def corrected(body, hints):
    """Apply proof-local candidates. The caller must recheck against the original declaration."""
    raw = body.encode()
    changes = []
    for kind, a, b, text in hints:
        if not 0 <= a < b <= len(raw):
            continue
        try:
            old = raw[a:b].decode()
        except UnicodeDecodeError:
            continue
        if kind in {"deprecatedName", "sequence", "linter.unnecessarySimpa",
                    "simpaMismatch", "argumentMismatch"}:
            text = diagnostic_edit(kind, old, text)
            if not text or text == old:
                continue
        elif old == text or "\n" in text or "\r" in text or any(t in old for t in ("\n", "/-", "--", '"')):
            continue
        elif kind == "closed":
            # The final tactic became redundant. Keep bullets and sequences intact.
            if b != len(raw) or text or old not in {
                    "rfl", "assumption", "trivial", "simp", "simp_all", "ring",
                    "linarith", "nlinarith", "omega", "norm_num", "positivity", "done"}:
                continue
            line = raw.rfind(b"\n", 0, a)
            if line < 0 or raw[line+1:a].strip():
                continue
            a = line
        elif kind == "linter.unusedVariables":
            if text != "_" + old or not re.fullmatch(r"[\w']+", old):
                continue
        elif kind == "linter.style.haveILetI":
            if (old, text) not in (("letI", "let"), ("haveI", "have")):
                continue
        elif kind == "Lean.Linter.deprecatedAttr":
            if not all(re.fullmatch(r"[\w']+(?:\.[\w']+)*", name) for name in (old, text)):
                continue
        elif kind == "linter.unusedSimpArgs":
            # Only remove arguments. Refuse new flags, alternatives and extra tactics.
            pattern = r"(simp(?:_all)?|simpa)(?:\s+(only))?(?:\s*\[([\w.',\s←*]+)\])?"
            before, after = re.fullmatch(pattern, old), re.fullmatch(pattern, text)
            if not before or not after or before.groups()[:2] != after.groups()[:2]:
                continue
            args = [s.strip() for s in (before[3] or "").split(",")]
            keep = [s.strip() for s in after[3].split(",")] if after[3] else []
            if not any(args[:i] + args[i+1:] == keep for i in range(len(args))):
                continue
        else:
            continue
        if not any(a < stop and start < b for start, stop, _ in changes):
            changes.append((a, b, text.encode()))
    for start, stop, replacement in sorted(changes, reverse=True):
        raw = raw[:start] + replacement + raw[stop:]
    result = raw.decode()
    return result if result != body and 0 < len(result) <= 32768 else None


def check_proposals(exchange, slot, lanes, request):
    """Keep the original diagnostics unless Lean verifies a corrected body."""
    def chunk(rows):
        result = exchange(dict(slot=slot, lanes=lanes, merge=rows))
        if isinstance(result, dict) and "error" in result:
            raise ValueError(result["error"])
        if not isinstance(result, list) or [a["index"] for a in result] != [x["index"] for x in rows]:
            raise ValueError("Incomplete merge response from Lean")
        return result

    def send(rows):
        return [r for i in range(0, len(rows), CHUNK) for r in chunk(rows[i:i+CHUNK])]

    answers = send(request)
    original = {a["index"]: a for a in answers}
    batch = list(zip(request, answers))
    for n in (1, 2):
        retry = []
        for row, answer in batch:
            if "choice" in answer or not row["advise"] or not answer.get("hints"):
                continue
            if fixed := corrected(row["bodies"][0], answer.pop("hints")):
                retry.append(dict(index=row["index"], bodies=[fixed],
                                  budgets=row["budgets"][:1], advise=n == 1))
        if not retry:
            break
        batch = list(zip(retry, send(retry)))
        for row, answer in batch:
            target = original[row["index"]]
            target["retries"] = n
            if "choice" in answer:
                target.update(choice=0, corrected=row["bodies"][0])
    return answers


def complete_batch(merged, spans, choices, request, preflight):
    """Try one integrated check when every proposed proof is a first choice.

    Only attempt a complete, high-confidence plan. A failed candidate still
    needs isolated feedback so that the author can keep the successful ones.
    """
    from transfer import HOLE
    if preflight is None or len(request) < 8 or len(request) != len(choices):
        return False
    edits, parts, cursor = [], [], 0
    for i, (start, stop) in spans:
        if i not in choices:
            if HOLE.fullmatch(merged[start:stop].decode()):
                return False
            continue
        text, origin = next(iter(choices[i].items()))
        if not isinstance(origin, dict) or not (origin.get("exact") or "plan" in origin):
            return False
        body = text.encode()
        parts.extend([merged[cursor:start], body])
        edits.append((i, len(body)))
        cursor = stop
    if len(edits) != len(choices):
        raise ValueError("Missing Lean command ranges in complete proposal")
    parts.append(merged[cursor:])
    source = b"".join(parts).decode()
    if re.search(r"\b(?:sorry|admit)\b", source):
        return False
    return preflight(source, edits)


def combine(job, exchange, slot, lanes, row, query=None, *, preflight=None):
    """Use a common draft as the only source of theorem statements and imports."""
    from solve import digest, rewrite
    candidates = job.args.get("candidates")
    donor = job.args.get("donor")
    plans = job.args.get("plan")
    if len(job.args["modules"]) != 1:
        raise ValueError("Combine needs one draft module")
    if donor is not None or plans is not None:
        if candidates is not None or (donor is not None and
                                      (not isinstance(donor, str) or not donor.strip())):
            raise ValueError("Select trusted proof sources or candidate files")
        candidates = []
    elif (not isinstance(candidates, list) or not 1 <= len(candidates) <= 32
          or any(not isinstance(c, str) for c in candidates)):
        raise ValueError("Supply 1–32 complete candidate source texts")
    _, _, _, path, body = job.batch.files[job.args["modules"][0]]
    merged, original = job.source.encode(), body.encode()
    start, first = min((i, line) for i, (p, line) in job.mapping.items() if p == path)
    def offset(data, line):
        return sum(len(s)+1 for s in data.split(b"\n")[:line-1])
    top, head = offset(merged, start), offset(original, first)
    if not merged[top:].startswith(original[head:]):
        raise ValueError("Draft body no longer matches its source map")
    if "_ranges" not in row:
        row["_ranges"] = exchange(dict(indexSlot=slot))
    spans = row["_ranges"]
    local = [(i, (a-top+head, b-top+head)) for i, (a, b) in spans
             if top <= a < b <= top+len(original)-head]
    if not local and donor is None:
        raise ValueError("No supported theorem bodies in the selected module")
    choices, ranges = {}, dict(local)
    if donor is not None:
        from transfer import propose
        choices = propose(donor, path, body, local)
    if plans is not None:
        add_plans(plans, choices, local, original, checked=bool(query and job.args.get("local")))
    for pos, src in enumerate(candidates, 1):
        src = src.removeprefix("\ufeff").replace("\r\n", "\n")
        if src == body:
            continue
        diff = edits(body, src, local, range(first, body.count("\n")+2), limit=len(local))
        if diff is None:
            raise ValueError(f"Candidate {pos} must change only theorem bodies")
        for item in diff[0]:
            choices.setdefault(item["index"], {}).setdefault(item["body"], pos)
    if not choices and job.args["op"] != "solve":
        raise ValueError("Supply edits to one or more theorems")
    leaf_trials, outlines = 0, []
    if query and query["split"] and plans is not None:
        leaf_trials, outlines = complete_plans(choices, ranges, original, start-first,
                                              exchange, slot, row, query)
    # This row belongs to a single immutable draft in the worker. An edit to
    # one plan entry leaves the other theorem environments and proposals intact.
    known = row.get("_bodies", {})
    # Do not spend a full command budget on speculative transplants. A plan
    # supplied by the agent or a same-name, same-statement donor gets the
    # original budget. Successful screened proposals are checked normally too.
    def screen(origin):
        if (query and isinstance(origin, dict) and "file" in origin and not origin.get("exact")
                and query["budget"] < 200000):
            return query["budget"]
        return 0
    advise = bool(query and (query["guided"] or job.args.get("trial_source")))
    keys = {i: (i, tuple(choices[i]), tuple(map(screen, choices[i].values())), advise)
            for i in sorted(choices)}
    request = [dict(index=i, bodies=list(choices[i]), budgets=list(keys[i][2]), advise=advise)
               for i in keys if keys[i] not in known]
    together = bool(query and not query["fix"] and complete_batch(merged, spans, choices, request, preflight))
    if together:
        answers = [dict(index=r["index"], choice=0) for r in request]
    else:
        answers = check_proposals(exchange, slot, lanes, request) if request else []
    new = {keys[a["index"]]: a for a in answers}
    # A proof in a verified file can use declarations produced by other
    # proofs. Never reuse that result as a verdict on an isolated proposal.
    current = {key: known[key] if key in known else new[key] for key in keys.values()}
    if not together:
        row["_bodies"] = current
    accepted, pending, attempts = [], [], 0
    starts = [0, *(m.end() for m in re.finditer(b"\n", original))]
    for index, key in keys.items():
        item = current[key]
        a, b = ranges[index]
        line = bisect_right(starts, a)
        col = len(original[original.rfind(b"\n", 0, a)+1:a].decode()) + 1
        options = list(choices[index].items())
        if key in new:
            attempts += item.get("retries", 0)
        if "choice" not in item:
            rejection = dict(line=line, column=col, errors=item["errors"] or ["No matching old proof"])
            if options:
                rejection["candidate"] = options[0][1]
                if query:
                    # Keep precisely the body that produced errors[0]. A suggested
                    # rename or a partly solved outline can differ from its source.
                    rejection["body"] = options[0][0]
                    rejection["start"] = line + start - first + int(bool(key[2][0]))
                    # A multiline "by\n  sorry" is reported at the sorry token.
                    rejection["site"] = line + original[a:b].count(b"\n")
            pending.append(rejection)
            if key in new:
                attempts += len(options)
            continue
        if key in new:
            attempts += len(options) if "corrected" in item else item["choice"] + 1
        term, candidate = options[item["choice"]]
        if "corrected" in item:
            term, candidate = item["corrected"], dict(candidate, corrected=item["retries"])
        accepted.append(dict(line=line, column=col, original=original[a:b].decode(),
                             tactic=term, candidate=candidate))
    merged_edits = [dict(e, line=e["line"]+start-first) for e in accepted]
    return rewrite(job.source, merged_edits), dict(
        path=str(path), source_sha256=digest(body), sites=len(choices), remaining=len(pending),
        edits=accepted, pending=pending, attempts=attempts, reused_bodies=len(keys)-len(new),
        leaf_trials=leaf_trials, outlines=outlines, jointly_checked=len(keys) if together else 0)


def check_dependencies(requested, response):
    actual = dict(response["axioms"])
    if set(actual) != set(requested):
        return False, "Missing exact axiom report after replay."
    lines = []
    for name in requested:
        deps = sorted(set(actual[name]))
        extra = set(deps) - ALLOWED
        if extra:
            return False, f"{name} depends on {', '.join(sorted(extra))}"
        lines.append(f"'{name}' depends on axioms: [{', '.join(deps)}]")
    return True, "\n".join(lines)
