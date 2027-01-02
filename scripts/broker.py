"""Project-local Lean worker pool. The dispatcher owns workers and build barriers."""
from __future__ import annotations

import collections
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from contextlib import suppress
import json
import os
from pathlib import Path
from queue import Queue, Empty
import secrets
import sqlite3
import subprocess as sp
from tempfile import TemporaryDirectory
import threading
import time
from dataclasses import dataclass, field

from batch import Batch, DeclarationError, Import, name, profile_report, report, header, stamp
import native
from images import Image


def common(a, b):
    """Number of identical leading characters in two source strings."""
    lo, hi = 0, min(len(a), len(b)) + 1
    while hi - lo > 1:
        n = (lo + hi) // 2
        if a[:n] == b[:n]:
            lo = n
        else:
            hi = n
    return lo


class Plan(Batch):
    """Read each unchanged local dependency once, even across requests."""
    def __init__(self, cache, src, lib, targets, overlay, verified=None):
        self.cache = cache
        self.selected = {src / (n.replace(".", "/") + ".lean") for n in targets}
        super().__init__(src, lib, targets, overlay=overlay, verified=verified)

    def read_source(self, path, sm):
        if path in self.overlay or path in self.selected:
            return super().read_source(path, sm)
        if path not in self.cache or self.cache[path][0] != sm:
            self.cache[path] = (sm, super().read_source(path, sm))
        return self.cache[path][1]

@dataclass
class Job:
    args: dict
    future: Future = field(default_factory=Future)
    start: float = field(default_factory=time.perf_counter)
    batch: object = None
    source: str = ""
    mapping: dict = field(default_factory=dict)
    probe: dict | None = None
    source_id: str | None = None

    def tactic_position(self):
        codes = self.args.get("tactics")
        if (len(self.args["modules"]) != 1 or not isinstance(codes, list) or
                not 1 <= len(codes) <= 16 or
                any(not isinstance(c, str) or not c.strip() for c in codes)):
            raise ValueError("Provide one module and 1 to 16 nonempty tactics")
        path = self.batch.files[self.args["modules"][0]][3]
        line = self.args.get("line")
        merged = next((i for i, p in self.mapping.items() if p == (path, line)), None)
        if type(line) is not int or merged is None:
            raise ValueError("Expected a body line in the selected file")
        text = self.source.split("\n")[merged - 1]
        col = self.args.get("column", len(text) - len(text.lstrip()) + 1)
        if type(col) is not int or not 1 <= col <= len(text) or text[col-1].isspace():
            raise ValueError("Use the first character of a tactic, counting from 1")
        return dict(line=merged, column=col, tactics=codes)

    def repairs(self):
        """Create branch checks from one captured source and dependency graph."""
        pos = self.tactic_position()
        end = self.args.get("through")
        if type(end) is not int or end < self.args["line"]:
            raise ValueError("End repair at or after the edited line")
        if any("\n" in c or "\r" in c for c in pos["tactics"]):
            raise ValueError("Supply single-line replacements. Use focus for multiline edits.")
        prefix, mapping = self.batch.render([], through=end)
        index = pos["line"] - 1
        prefix_lines, full_lines = prefix.split("\n"), self.source.split("\n")
        before = full_lines[index][:pos["column"] - 1]
        branches = []
        for code in dict.fromkeys(pos["tactics"]):
            prefix_lines[index] = before + code
            branch = Job(dict(op="focus", through=end, axioms=[]), batch=self.batch,
                         source="\n".join(prefix_lines), mapping=mapping)
            branches.append((code, branch))
        return branches, index, before, full_lines

    def finish(self, ok, output="", **fields):
        if not self.future.done():
            if self.source_id is not None:
                fields["source_id"] = self.source_id
            if self.args.get("trial_source") and fields.get("scope") == "full_preflight":
                fields["scope"] = "provisional_module"
            if self.args.get("op") == "iterate" and fields.get("mode") in (
                    "first", "incremental", "hit", "joined"):
                fields["scope"] = "full_preflight"
                if "replay_reason" in self.args:
                    fields["replay_reason"] = self.args["replay_reason"]
            if self.args.get("op") == "focus":
                scope = "profile_prefix" if "profile_from" in self.args else "prefix"
                fields.update(scope=scope, through=self.args.get("through"))
                if fields.get("mode") in ("first", "incremental", "hit", "joined"):
                    fields["base_mode"], fields["mode"] = fields["mode"], "focus"
            self.future.set_result(dict(ok=ok, output=output,
                seconds=round(time.perf_counter() - self.start, 5), **fields))


@dataclass
class Group:
    """Read all answers in order without blocking the dispatcher or a Lean worker."""
    jobs: list[Job]

    def result(self):
        rows = [j.future.result() for j in self.jobs]
        return dict(ok=all(r["ok"] for r in rows), mode="batch", results=rows,
                    seconds=round(time.perf_counter() - self.jobs[0].start, 5))


class Worker:
    """One Lean environment and a bounded bank of immutable branch snapshots."""
    def __init__(self, cmd, slots, parallel, stats, env, *, portable=False):
        self.cmd, self.slots, self.parallel = cmd, slots, parallel
        self.portable = portable
        self.env = env
        self.stats = stats
        self.proc = None
        self.checkpoint = None
        self.catalog = None
        self.prefix = "flow-" + secrets.token_hex(12)
        self.bank = collections.OrderedDict()
        self.executor = ThreadPoolExecutor(max_workers=1)
        self.tail = None
        self.pending = []
        self.pending_lock = threading.Lock()
        self.resolved = False

    def schedule(self, jobs):
        # Idle workers start immediately. Arrivals during a check can share
        # the next Lean exchange without adding a timer to every request.
        with self.pending_lock:
            if not self.pending:
                self.tail = self.executor.submit(self.take_pending)
            self.pending.extend(jobs)

    def take_pending(self):
        with self.pending_lock:
            jobs, self.pending = self.pending, []
        self.resolved = False
        self.run(jobs)
        # Keep failed trials resident for the next correction. Only a
        # completed interactive draft can donate its idle slot to the scan.
        self.resolved = all(j.args.get("trial_source") and j.future.done()
                            and j.future.result().get("ok") for j in jobs)

    def stop(self):
        self.bank.clear()
        self.checkpoint = None
        self.catalog = None
        if self.proc:
            p, self.proc = self.proc, None
            with suppress(OSError):
                p.stdin.close()
            try:
                p.wait(timeout=10)
            except sp.TimeoutExpired:
                p.kill()
                p.wait()
            p.stdout.close()

    def close(self):
        self.executor.shutdown(wait=True)
        self.stop()

    def exchange(self, data):
        p = self.proc
        p.stdin.write(json.dumps(data, ensure_ascii=False) + "\n")
        p.stdin.flush()
        diagnostics = collections.deque(maxlen=25)
        for line in p.stdout:
            extra, sep, rest = line.partition(self.prefix)
            if extra:
                diagnostics.append(extra)
            if sep:
                return json.loads(rest)
        raise RuntimeError("Lean worker exited. " + "".join(diagnostics)[-3000:])

    def start(self, source, action, directory):
        self.stop()
        start = time.perf_counter()
        if action == "import" and not self.portable:
            action = "track"
        self.proc = sp.Popen([*self.cmd, action, str(directory), self.prefix], env=self.env,
                             stdin=sp.PIPE, stdout=sp.PIPE, stderr=sp.STDOUT,
                             encoding="utf-8", errors="replace")
        self.stats("starts", 1)
        data = self.exchange(source)
        if not data["ready"]:
            if action == "stage":
                raise DeclarationError(data["output"])
            raise ValueError(data["output"])
        self.can_capture = data.get("canCapture", False)
        self.loaded_from = Path(directory) if data["restored"] else None
        self.timing = dict(import_ms=data["import_ms"], restored=data["restored"],
                           startup_s=round(time.perf_counter() - start, 5))
        if data.get("resuming"):
            # A checkpoint is an immutable parent, never a cached verdict.
            # Reserve one index beyond the live, evictable slots.
            text = self.exchange(dict(checkpointSlot=self.slots))
            if not isinstance(text, str):
                raise ValueError("Failed to open the saved proof checkpoint")
            self.checkpoint = {"_full": text}
            self.timing.update(checkpoint=True, startup_s=round(time.perf_counter()-start, 5))
            self.stats("checkpoints", 1)
        if data["restored"]:
            self.stats("restores", 1)
        elif action == "load":
            self.stats("invalidated", 1)
        for k in ("import_ms", "modules", "regions"):
            self.stats(k, data[k])
        return data

    def stage(self, text, module, flags, target=""):
        """Keep the exact file's proof states from its provisional compilation."""
        options = [f.removeprefix("-D").split("=", 1) for f in flags]
        data = self.start(dict(text=text, options=options, out=str(target)), "stage", module)
        lines = data["holes"]
        self.bank[0] = text, dict(slot=0, ok=not lines, output="", millis=0)
        return lines

    def trials(self, row, query):
        # A row belongs to one exact Lean snapshot. Slot replacement or
        # restart discards its memo, even if a later goal prints identically.
        pos = query["line"], query["column"]
        memo = row.get("_memo")
        known = memo[1] if memo and memo[0] == pos else {}
        codes = query["tactics"]
        missing = list(dict.fromkeys(c for c in codes if c not in known))
        if missing:
            data = self.exchange(dict(query, slot=row["slot"], tactics=missing))
            if "error" in data:
                return data
            if len(data["trials"]) != len(missing):
                raise RuntimeError("Invalid trial count")
            known = known | dict(zip(missing, data["trials"]))
            context = {k: data[k] for k in ("goal", "other_goals")}
        else:
            context = memo[2]
        # Preserve earlier alternatives when a writer pivots on the very same snapshot.
        # Never share this cache across a new position, file or worker.
        row["_memo"] = pos, dict(list(known.items())[-48:]), context
        self.stats("trial_runs", len(missing))
        self.stats("trial_hits", len(codes) - len(missing))
        return dict(context, trials=[known[c] for c in codes], trial_runs=len(missing))

    def find(self, queries, limit):
        """Ask the live header for exact types. Only misses need a name index."""
        from premises import Catalog

        def describe(names):
            rows = self.exchange(dict(signatures=list(dict.fromkeys(names))))
            if not isinstance(rows, list):
                raise ValueError(rows.get("error", "Expected Lean signatures"))
            return {r["name"]: r for r in rows}

        # A projection is a term, but its parent can be an exact library name.
        hits = describe([*queries, *(Catalog.base(q) for q in queries)])
        choices = {}
        for q in queries:
            if q in hits:
                choices[q] = [q]
                continue
            if (base := Catalog.base(q)) in hits:
                choices[q] = [base]
                continue
            if self.catalog is None:
                data = self.exchange(dict(importedNames=True))
                if not isinstance(data, str):
                    raise ValueError(data.get("error", "Expected imported names"))
                self.catalog = Catalog(data.splitlines())
            choices[q] = self.catalog.lookup(q, limit)
        extra = [n for ns in choices.values() for n in ns if n not in hits]
        if extra:
            hits.update(describe(extra))
        return [dict(query=q, exact=q in hits, matches=[hits[n] for n in ns if n in hits])
                for q, ns in choices.items()]

    def inputs(self, job, slot):
        project = list(job.batch.dependencies)
        project.extend(m for m, _ in job.batch.frontier if job.batch.seen_time(m))
        rows = self.exchange(dict(inputsSlot=slot, modules=project, queries=job.args["inputs"]))
        if not isinstance(rows, list):
            raise ValueError(rows.get("error", "Expected Lean binders"))
        groups = {}
        for row in rows:
            key = row.pop("name"), row.pop("kind")
            groups.setdefault(key, []).append(row)
        result = [dict(name=n, kind=k, count=len({r["declaration"] for r in uses}), uses=uses)
                  for (n, k), uses in groups.items()]
        return sorted(result, key=lambda group: (-group["count"], group["name"]))

    def answer(self, jobs, row, mode, parent_chars=0):
        for i, j in enumerate(jobs):
            effective = "joined" if i else mode
            self.stats(effective, 1)
            if not j.batch.unchanged():
                j.finish(False, "Inputs changed during check. Retry with current files.", mode="stale")
                continue
            try:
                ok, msg = report(row["output"], not row["ok"], j.args["axioms"], j.mapping)
                if ok and j.args["op"] in ("check", "iterate"):
                    reports = "".join(f"#print axioms {n}\n" for n in j.args["axioms"])
                    row["_full"] = j.source.removesuffix(reports)
                if j.probe is not None:
                    start = time.perf_counter()
                    r = self.trials(row, j.probe)
                    if "track" in j.args and "error" not in r:
                        import coach
                        at = j.probe["line"], j.probe["column"]
                        before = j.source.split("\n", at[0])
                        prefix = "\n".join([*before[:at[0]-1], before[at[0]-1][:at[1]-1]])
                        context = coach.digest(repr((j.batch.key(), prefix, at)))
                        try:
                            coach.guide(j.args, r, context,
                                        lambda codes: self.trials(row, dict(j.probe, tactics=codes)))
                        except (OSError, ValueError, sqlite3.Error) as e:
                            r["history_error"] = str(e)
                    if "error" in r:
                        j.finish(False, r["error"], mode="probe-error")
                        continue
                    if not j.batch.unchanged():
                        j.finish(False, "Inputs changed during probe", mode="stale")
                        continue
                    self.stats("trials", len(r["trials"]))
                    j.finish(True, msg, mode="probe", scope="first_goal_only",
                             base_ok=ok, base_mode=effective,
                             probe_ms=round((time.perf_counter()-start)*1000, 3), **r)
                    continue
                extra = {}
                if "errors" in row and "warnings" in row:
                    extra.update(errors=row["errors"], warnings=row["warnings"],
                                 warnings_only=bool(row["warnings"] and not row["errors"]))
                if j.args["op"] == "claims":
                    extra["scope"] = "claim_preflight"
                if ok and "inputs" in j.args:
                    extra["inputs"] = self.inputs(j, row["slot"])
                    if not j.batch.unchanged():
                        j.finish(False, "Inputs changed during declaration inspection", mode="stale")
                        continue
                if j.args["op"] == "focus" and "profile_from" in j.args:
                    source = j.batch.files[j.batch.targets[0]][4]
                    msg, extra["profile"] = profile_report(msg, source, j.args["profile_from"],
                                                           j.args["through"], j.args["budget"])
                if ok and j.args.get("suggest") and len(j.batch.dependencies) > 1:
                    impact = j.batch.impact()
                    if impact["mathlib_entries"]:
                        extra["import_impact"] = impact
                if not ok and j.args.get("suggest"):
                    from premises import Catalog
                    if queries := Catalog.missing(msg):
                        try:
                            extra["suggestions"] = self.find(queries, 3)
                        except ValueError as exc:
                            extra["lookup_error"] = str(exc)
                        if not j.batch.unchanged():
                            j.finish(False, "Inputs changed during lookup", mode="stale")
                            continue
                j.finish(ok, msg, mode=effective, lean_ms=0 if effective in ("hit", "joined")
                         else row["millis"], reused_prefix_chars=parent_chars,
                         **extra,
                         **(self.timing if effective == "first" else {}))
            except ValueError as e:
                j.finish(False, str(e), mode=effective)

    def repair(self, job):
        # All stages run on the same worker before the next build barrier.
        branches, index, before, lines = job.repairs()
        attempts = []
        for offset in range(0, len(branches), self.parallel):
            wave = branches[offset:offset + self.parallel]
            self.check_jobs([branch for _, branch in wave])
            chosen = None
            for code, branch in wave:
                result = branch.future.result()
                if result["mode"] != "focus":
                    job.finish(False, result["output"], mode=result["mode"])
                    return
                attempts.append(dict(tactic=code, ok=result["ok"], output=result["output"][:600]))
                if result["ok"] and chosen is None:
                    chosen = code
            if chosen is None:
                continue
            lines[index] = before + chosen
            full = Job(dict(op="check", axioms=job.args["axioms"]), batch=job.batch,
                       source="\n".join(lines), mapping=job.mapping)
            self.check_jobs([full])
            result = full.future.result()
            job.finish(result["ok"], result["output"], mode="repair", scope="full_preflight",
                       selected=chosen, replacement=lines[index], attempts=attempts,
                       through=job.args["through"], full_mode=result["mode"])
            return
        job.finish(False, "No candidate passed the prefix check.", mode="repair",
                   scope="prefix", through=job.args["through"], selected=None, attempts=attempts)

    def check_complete(self, job, base_slot, source, edits):
        """Check the whole file once, then compare its commands with the immutable draft."""
        if self.slots < 2:
            return False
        self.bank.move_to_end(base_slot)
        full = Job(dict(op="check", axioms=job.args["axioms"]), batch=job.batch,
                   source=source, mapping=job.mapping)
        self.check_jobs([full])
        result = full.future.result()
        if result["mode"] not in ("first", "incremental", "hit"):
            raise ValueError(result["output"])
        if not result["ok"]:
            return False
        checked = next(k for k, (s, _) in self.bank.items() if s == source)
        verified = self.exchange(dict(verifyAgainst=base_slot, slot=checked, proofBytes=edits))
        if type(verified) is not bool:
            raise ValueError("Incomplete Lean proof comparison")
        return verified

    def solve(self, job):
        import solve
        op = job.args["op"]
        query = solve.query(job, self.parallel) if op == "solve" else None
        if type(job.args.get("local", False)) is not bool:
            raise ValueError("Expected a boolean for local")
        if op == "solve" and job.args.get("local"):
            self.solve_local(job, query)
            return
        # The draft may contain many errors. Its InfoTree, not its verdict,
        # is the input to search. Keep this operation inside one build barrier.
        base = Job(dict(op="check", axioms=job.args["axioms"]), batch=job.batch,
                   source=job.source, mapping=job.mapping)
        self.check_jobs([base])
        before = base.future.result()
        if before["mode"] not in ("first", "incremental", "hit"):
            job.finish(False, before["output"], mode=before["mode"])
            return
        slot = next(k for k, (s, _) in self.bank.items() if s == job.source)
        start = time.perf_counter()
        try:
            proposals = job.args.get("donor") is not None or job.args.get("plan") is not None
            if op == "combine" or proposals:
                from iterate import combine
                source, info = combine(job, self.exchange, slot, self.parallel, self.bank[slot][1], query,
                                       preflight=lambda text, edits: self.check_complete(job, slot, text, edits))
            if op == "solve":
                incoming, transfers, reused_bodies, rejected = [], 0, 0, []
                leaf_trials, outlines, jointly = 0, [], 0
                if proposals:
                    jointly = info["jointly_checked"]
                    incoming, transfers = info["edits"], info["attempts"]
                    reused_bodies = info["reused_bodies"]
                    leaf_trials, outlines = info["leaf_trials"], info["outlines"]
                    for item in info["pending"]:
                        candidate = item.get("candidate")
                        if candidate:
                            # Keep the first old location and the reason the
                            # transplant failed, even if no plan was supplied.
                            if "file" in candidate:
                                item = dict(item, errors=item["errors"][:1])
                            rejected.append(item)
                    query["transferred"] = solve.transfer_sites(job, incoming)
                reply, reused, trials = solve.search(self.exchange, slot, self.bank[slot][1], query)
                if "error" in reply:
                    job.finish(False, reply["error"], mode="solve-error")
                    return
                validated = solve.validate_bodies(job, self.exchange, slot, self.bank[slot][1],
                                                  reply, self.parallel)
                source, info = solve.substitutions(job, query, reply, incoming)
                planned = sum("plan" in e["candidate"] for e in incoming)
                info.update(reused_sites=reused, attempts=trials + transfers + leaf_trials,
                            leaf_trials=leaf_trials, outlines=outlines,
                            transferred=len(incoming)-planned, planned=planned, rejected=rejected,
                            reused_bodies=reused_bodies, body_attempts=transfers,
                            proof_checks=validated, jointly_checked=jointly)
                self.stats("solve_reused", reused)
        except ValueError:
            raise
        except Exception:
            self.stop()
            raise
        search_ms = round((time.perf_counter() - start) * 1000, 3)
        if not job.batch.unchanged():
            job.finish(False, "Inputs changed during search", mode="stale")
            return
        self.stats(op + "_trials", info["attempts"])
        self.stats(op + "_edits", len(info["edits"]))
        if info["remaining"]:
            # Retain the draft's InfoTrees. Rebuilding a known-incomplete
            # suffix after every failed guess wastes an entire agent round.
            job.finish(False, "Some goals remain open", mode=op, scope="goal_trials",
                       base_mode=before["mode"], base_ms=before.get("lean_ms", 0),
                       search_ms=search_ms, recheck_ms=0, **info)
            return
        result = before
        if source != job.source:
            mapping = job.mapping
            if op == "combine" or info.get("transferred") or info.get("planned"):
                path = Path(info["path"])
                body = solve.rewrite(job.batch.files[job.args["modules"][0]][4], info["edits"])
                merged = Batch(job.batch.src, job.batch.lib, job.args["modules"],
                               overlay={**job.batch.overlay, path: body}, verified=job.batch.verified,
                               use_built=job.batch.use_built)
                merged.stage_flags = job.batch.stage_flags
                expected, mapping = merged.render(job.args["axioms"])
                if expected != source or not job.batch.unchanged():
                    raise ValueError("Proof candidates changed the file structure or inputs")
            full = Job(dict(op="check", axioms=job.args["axioms"]), batch=job.batch,
                       source=source, mapping=mapping)
            self.check_jobs([full])
            result = full.future.result()
        if result["mode"] not in ("first", "incremental", "hit"):
            job.finish(False, result["output"], mode=result["mode"])
            return
        job.finish(result["ok"] and not info["remaining"], result["output"],
                   mode=op, scope="full_preflight", base_mode=before["mode"],
                   full_mode=result["mode"], search_ms=search_ms,
                   base_ms=before.get("lean_ms", 0),
                   recheck_ms=result.get("lean_ms", 0) if result != before else 0, **info)

    def solve_local(self, job, request):
        import solve
        if job.args.get("donor") is not None or job.args.get("write") or job.args.get("drafts"):
            raise ValueError("Local goal search requires an existing checked module and is read-only")
        proposed = job.args.get("plan") is not None
        plan = self.proof_plan(job, exact=proposed)
        if not plan:
            if proposed:
                raise ValueError("Local proof plans require the exact source from a check or checkpoint")
            raise ValueError("Check or prepare the good version first. Edit only theorem bodies.")
        slot, row, changes, offsets = plan
        start = time.perf_counter()
        if proposed:
            from iterate import combine
            if request["hints"]:
                raise ValueError("Give alternatives in the local proof plan instead of --at")
            source, info = combine(job, self.exchange, slot, self.parallel, row, request)
            info.update(planned=len(info["edits"]), isolated=info["sites"],
                        attempts=info["attempts"] + info["leaf_trials"])
        else:
            request["isolate"] = [dict(edit=e, delta=offsets[e["index"]]) for e in changes]
            reply, reused, trials = solve.search(self.exchange, slot, row, request)
            if "error" in reply:
                job.finish(False, reply["error"], mode="solve-error")
                return
            source, info = solve.substitutions(job, request, reply)
            info.update(reused_sites=reused, attempts=trials, isolated=len(changes))
        info.update(local=True, checkpoint=slot == self.slots,
                    search_ms=round((time.perf_counter()-start)*1000, 3))
        self.stats("local_trials", info["attempts"])
        if not job.batch.unchanged():
            job.finish(False, "Inputs changed during local search", mode="stale")
            return
        if info["remaining"]:
            job.finish(False, "Some goals remain open", mode="solve", scope="goal_trials", **info)
            return
        # Re-elaborate the proposed proof bodies. A successful trial in a
        # tactic context alone does not establish a theorem's original type.
        batch = job.batch
        module = job.args["modules"][0]
        path = batch.files[module][3]
        body = solve.rewrite(batch.files[module][4], info["edits"])
        merged = Batch(batch.src, batch.lib, [module], overlay={**batch.overlay, path: body},
                       verified=batch.verified, use_built=batch.use_built)
        expected, mapping = merged.render(job.args["axioms"])
        if source != expected or not batch.unchanged():
            raise ValueError("Local search changed the module structure or inputs")
        after = Job(dict(op="iterate", modules=[module], axioms=job.args["axioms"]),
                    batch=merged, source=source, mapping=mapping)
        self.iterate(after)
        verdict = after.future.result()
        if not batch.unchanged():
            job.finish(False, "Inputs changed during local recheck", mode="stale")
            return
        job.finish(verdict["ok"], verdict["output"], mode="solve", scope=verdict.get("scope", "error"),
                   recheck_ms=verdict.get("lean_ms", 0), replayed=verdict.get("replayed", 0),
                   suffix=verdict.get("suffix", 0), replay_reason=verdict.get("replay_reason"), **info)

    def proof_plan(self, job, *, exact=False):
        import iterate
        # Only full checks create reusable snapshots. A body-only or replay
        # result never enters the ordinary preflight cache.
        sources = job.batch.files
        paths = {sources[m][3] for m in job.args["modules"]}
        allowed = {i for i, (p, _) in job.mapping.items() if p in paths}
        if not self.portable and (not self.proc or self.proc.poll() is not None):
            image = Image(Path(self.cmd[-1]), job.batch, proofs=True)
            if image.exists():
                self.start(job.source, "load", image.directory)
        if self.proc and self.proc.poll() is None:
            current = job.batch.render([])[0]
            parents = [(key, *self.bank[key]) for key in reversed(self.bank)]
            if self.checkpoint:
                parents.append((self.slots, self.checkpoint["_full"], self.checkpoint))
            for slot, source, row in parents:
                if exact:
                    if row.get("_full") == current:
                        return slot, row, [], {}
                    continue
                if source == job.source and job.args["op"] == "iterate":
                    break
                if "_full" not in row:
                    continue
                if "_ranges" not in row:
                    row["_ranges"] = self.exchange(dict(indexSlot=slot))
                spans = row["_ranges"]
                if not isinstance(spans, list):
                    raise ValueError("Invalid theorem index from Lean")
                plan = iterate.edits(row["_full"], current, spans, allowed)
                if not plan:
                    continue
                changes, offsets = plan
                return slot, row, changes, offsets
        return None

    def iterate(self, job):
        import iterate
        plan = self.proof_plan(job)
        if plan:
            slot, _, changes, offsets = plan
            all_later = job.args.get("replay", False)
            replay = bool(job.args["axioms"]) or all_later
            start = time.perf_counter()
            result = self.exchange(dict(slot=slot, changes=changes, replay=replay, allLater=all_later,
                                        axioms=job.args["axioms"], lanes=self.parallel))
            ms = round((time.perf_counter()-start)*1000, 3)
            if not job.batch.unchanged():
                job.finish(False, "Inputs changed during proof check", mode="stale")
                return
            if result.get("full"):
                if replay:
                    job.args["replay_reason"] = result.get("reason", "Needs a full source check")
                self.check_jobs([job])
                return
            if "error" in result:
                job.finish(False, result["error"], mode="iteration-error")
                return
            if "failure" in result:
                index, msg = result["failure"]
                mapping = {i - offsets[index]: p for i, p in job.mapping.items()}
                _, msg = report(msg, True, [], mapping)
                job.finish(False, msg, scope="edited_proofs", mode="iterate", lean_ms=ms)
                return
            if result.get("checked") != len(changes):
                raise ValueError("Incomplete response for proof edits")
            ok, msg = (iterate.check_dependencies(job.args["axioms"], result)
                       if replay else (True, ""))
            self.stats("body_edits", len(changes))
            self.stats("replayed", result.get("replayed", 0))
            scope = "kernel_replay" if all_later else "kernel_dependencies" if replay else "edited_proofs"
            job.finish(ok, msg, mode="iterate", scope=scope, suffix=result.get("suffix", 0),
                       edited=len(changes), replayed=result.get("replayed", 0), lean_ms=ms,
                       checkpoint=slot == self.slots)
            return
        self.check_jobs([job])

    def run(self, jobs):
        workflows = {"repair": self.repair, "solve": self.solve, "combine": self.solve, "iterate": self.iterate}
        for j in jobs:
            if j.args["op"] == "prepare":
                self.check_jobs([j])
        ordinary = [j for j in jobs if j.args["op"] not in workflows and j.args["op"] != "prepare"]
        if ordinary:
            self.check_jobs(ordinary)
        for j in jobs:
            if j.args["op"] in workflows:
                try:
                    workflows[j.args["op"]](j)
                except Exception as e:
                    j.finish(False, str(e), mode="input-error")

    def check_jobs(self, jobs):
        try:
            first = jobs[0]
            preparing = first.args["op"] == "prepare"
            need_start = not self.proc or self.proc.poll() is not None
            if preparing:
                proofs = first.args.get("proofs", False)
                image = Image(Path(self.cmd[-1]), first.batch, proofs=proofs)
                image.directory.parent.mkdir(parents=True, exist_ok=True)
                live = proofs and not need_start and self.can_capture
                with TemporaryDirectory(dir=image.directory.parent, prefix="prepare-") as tmp:
                    if live:
                        base = Job(dict(op="check", axioms=[]), batch=first.batch,
                                   source=first.source, mapping=first.mapping)
                        self.check_jobs([base])
                        outcome = base.future.result()
                        if not outcome["ok"]:
                            first.finish(False, outcome["output"], mode="prepare-error")
                            return
                        slot = next(i for i, (s, _) in self.bank.items() if s == first.source)
                        stored = self.exchange(dict(persistSlot=slot, directory=tmp, reserved=self.slots))
                        if stored is not True:
                            raise ValueError(stored.get("error", "Could not persist the live proof state"))
                        self.checkpoint = {"_full": first.source}
                        self.stats("live_saves", 1)
                        # Windows file mappings can hold the previous generation open.
                        if self.loaded_from == image.directory:
                            self.stop()
                        self.timing = dict(import_ms=0, restored=False, startup_s=0.0,
                                           checkpoint=True, base_mode=outcome["mode"])
                    else:
                        self.start(first.source, "capture" if proofs else "save", tmp)
                    if not first.batch.unchanged():
                        raise ValueError("Inputs changed during preparation")
                    size = image.publish(Path(tmp))
                self.stats("prepared", 1)
                first.finish(True, mode="prepared", bytes=size, live=live, **self.timing)
                # A later first body check on this live worker pays no import time.
                self.timing = dict(import_ms=0, restored=False, startup_s=0.0)
                return
            elif need_start and first.batch.stage_flags is not None:
                self.stage(first.source, first.batch.targets[0], first.batch.stage_flags)
            elif need_start and self.portable:
                self.start(first.source, "import", ".")
            elif need_start:
                image = Image(Path(self.cmd[-1]), first.batch, proofs=True)
                if not image.exists():
                    image = Image(Path(self.cmd[-1]), first.batch)
                self.start(first.source, "load" if image.exists() else "import", image.directory)
            # Identical pure proof inputs in the same wave share one result.
            groups = collections.defaultdict(list)
            for j in jobs:
                if j.args["op"] == "find":
                    timing = {}
                    if j is first and need_start:
                        timing, self.timing = self.timing, {}
                    try:
                        matches = self.find(j.args["queries"], j.args.get("limit", 3))
                    except ValueError as exc:
                        j.finish(False, str(exc), mode="lookup-error", **timing)
                        continue
                    if not j.batch.unchanged():
                        j.finish(False, "Imports changed during lookup", mode="stale")
                    else:
                        j.finish(True, mode="find", scope="imported_declarations", results=matches, **timing)
                    continue
                groups[j.source].append(j)
            missing = []
            for source, requests in groups.items():
                slot = next((s for s, (t, _) in self.bank.items() if t == source), None)
                if slot is None:
                    missing.append(source)
                else:
                    self.bank.move_to_end(slot)
                    self.answer(requests, self.bank[slot][1], "hit", len(source))
            while missing:
                # Seed an empty environment once before forking variants.
                take = min(len(missing), self.parallel if self.bank else 1, self.slots)
                pending, missing = missing[:take], missing[take:]
                available = [k for k in range(self.slots) if k not in self.bank] + list(self.bank)
                payload, metadata = [], {}
                for slot, src in zip(available, pending):
                    chars, parent = max(((common(src, text), k) for k, (text, _) in self.bank.items()),
                                        default=(0, self.slots))
                    payload.append(dict(slot=slot, parent=parent, text=src))
                    metadata[slot] = (src, chars)
                results = self.exchange(payload)
                if len(results) != len(pending) or {r["slot"] for r in results} != set(metadata):
                    raise ValueError("Invalid worker response")
                for row in results:
                    slot = row["slot"]
                    source, chars = metadata[slot]
                    self.bank[slot] = (source, row)
                    self.bank.move_to_end(slot)
                    self.answer(groups[source], row, "incremental" if chars else "first", chars)
        except Exception as e:
            self.stop()
            for j in jobs:
                j.finish(False, str(e), mode="worker-error")


class Pool:
    """One scheduler per project. Distinct headers can check in parallel."""
    def __init__(self, *, src=".", lib=".lake/build/lib/lean", direct=False,
                 threads=4, workers=2, slots=8, parallel=3, window_ms=0,
                 lakeargs=(), lean="lean", portable=False, cache=None, sketch=None):
        self.src, self.lib = Path(src), Path(lib)
        self.workers, self.slots, self.parallel = workers, slots, parallel
        self.window = window_ms / 1000
        self.lake = ["lake", *lakeargs]
        self.portable = portable
        self.env = dict(os.environ, LEAN_NUM_THREADS=str(threads))
        self.tactic_cache = None
        self.dependency_cache = cache.resolve() if cache else None
        self.packed = False
        self.workspace = None
        self.live = {}
        self.ready = {}
        self.offered = 0
        self.stage_flags = None
        self.verified = {}
        self.config = Batch.configuration()
        if cache:
            from from_cache import environment
            if self.src != Path("."):
                raise ValueError("A dependency cache requires the default source root")
            if sketch is not None:
                import graph
                self.stage_flags = graph.options(Path.cwd())
                lean, dirs, self.verified = sketch
                self.lib, search_path = dirs[1], os.pathsep.join(map(str, dirs))
            else:
                lean, self.lib, search_path = environment(cache, verified=self.verified)
            self.env["LEAN_PATH"] = search_path
            direct = True
        self.cmd = [] if direct else [*self.lake, "env"]
        if portable:
            self.binary = Path(__file__).with_name("Bridge.lean").resolve()
            self.cmd += [str(lean), "--run", str(self.binary)]
        else:
            import tactics
            root = native.prefix(lean if direct else "lean")
            if cache and (tactics.location(cache) / "build.json").exists():
                self.tactic_cache = cache
                os.environ["LEAN_PATH"] = self.env["LEAN_PATH"]
                self.binary = tactics.installed(root, cache, self.lib)
            else:
                self.binary = native.installed(root)
            self.cmd.append(str(self.binary))
            self.env["LEAN_SYSROOT"] = str(root)
            import regions
            self.packed = regions.enabled(root, cache, self.env)
        self.direct = direct
        self.queue = Queue()
        self.pool = collections.OrderedDict()
        self.cache = {}
        self.lock = threading.Lock()
        self.counts = collections.Counter()
        self.dispatch = threading.Thread(target=self.loop, daemon=True)
        self.dispatch.start()

    def add(self, k, n):
        with self.lock:
            self.counts[k] += n

    def stats(self):
        with self.lock:
            return dict(self.counts)

    def submit(self, args):
        job = Job(dict(args))
        if args.get("op") == "trial":
            import trial
            try:
                # The inner pool is independent of the long-running port.
                # Enqueue before its owner can unregister and join it.
                with self.lock:
                    return trial.submit(self.live, args)
            except (KeyError, ValueError, TypeError, AttributeError) as e:
                job.finish(False, str(e), mode="input-error")
                return job.future
        if args.get("op") == "batch":
            items = args.get("requests")
            allowed = ("check", "probe", "focus", "repair", "solve", "iterate", "combine")
            if (not isinstance(items, list) or not 1 <= len(items) <= 64 or
                    any(not isinstance(a, dict) or a.get("op") not in allowed or
                        "write" in a for a in items)):
                job.finish(False, "Supply 1–64 read-only proof requests", mode="input-error")
                return job.future
            group = Group([Job(dict(a)) for a in items])
            self.queue.put(group.jobs)
            return group
        self.queue.put([job])
        return job.future

    def request(self, **args):
        return self.submit(args).result()

    def offer(self, key, worker):
        """Bound outstanding handoffs, including when a client occupies every slot."""
        with self.lock:
            if self.offered >= self.workers:
                return False
            self.offered += 1
        worker.env = self.env
        worker.tail = Future()
        worker.tail.set_result(None)
        job = Job(dict(op="adopt", key=key, worker=worker))
        def accounted(_):
            with self.lock:
                self.offered -= 1
        job.future.add_done_callback(accounted)
        self.queue.put([job])
        return True

    def adopt(self, job, requested):
        key, worker = job.args["key"], job.args["worker"]
        if key not in self.pool and len(self.pool) >= self.workers:
            victim = next((k for k, w in self.pool.items()
                           if k not in requested and w.tail.done() and w.resolved), None)
            if victim is not None:
                self.pool.pop(victim).close()
                self.add("handovers", 1)
        if key in self.pool or len(self.pool) >= self.workers:
            worker.close()
        else:
            self.pool[key] = worker
            self.add("adopted", 1)
        job.finish(True)

    def close(self):
        self.queue.put(None)
        self.dispatch.join()

    def clear(self):
        self.release_workspace()
        for worker in self.pool.values():
            worker.close()
        self.pool.clear()
        self.cache.clear()

    def release_workspace(self):
        if self.workspace is not None:
            workspace, self.workspace = self.workspace, None
            workspace.close()

    def port(self, job):
        import port
        args = job.args
        try:
            if not self.dependency_cache or args.get("cache") != str(self.dependency_cache):
                raise ValueError("Use the same --cache as the active service")
            if args.get("portable") and not self.portable:
                raise ValueError("A portable port requires a portable project service")
            if self.config != Batch.configuration():
                raise ValueError("Project configuration changed. Restart the service.")
            for worker in self.pool.values():
                worker.tail.result()
            report = port.run(args["targets"], self.dependency_cache, Path(args["out"]),
                              donor=Path(args["donor"]) if args.get("donor") else None,
                              plans=[Path(p) for p in args.get("plans", [])],
                              resume=Path(args["resume"]) if args.get("resume") else None,
                              checkpoint=bool(args.get("checkpoint")), replay=bool(args.get("replay")),
                              split=args["split"], fix=bool(args.get("fix")), jobs=args["jobs"], budget=args["budget"],
                              portable=self.portable, owner=self)
            self.add("ports", 1)
            self.add("reused_drafts", report["reused_drafts"])
            job.finish(True, mode="port", report=report)
        except Exception as e:
            job.finish(False, str(e), mode="port-error")

    def invalidate(self, module, ext):
        """Disconnect readers of a replaced artifact, before renaming it on Windows."""
        if module is None:
            self.clear()
            return
        for key in list(self.pool):
            modern, imports, artifacts, _ = key
            if not any(path == module for path, _ in artifacts):
                continue
            if (modern and not self.portable and ext in (".olean.private", ".olean.server")
                    and not any(flags & Import.ALL for _, flags in imports)):
                continue
            self.pool.pop(key).close()
            self.add("invalidations", 1)

    def compile(self, j):
        """A private build has a single writer, shared with ordinary service checks."""
        import graph
        try:
            a = j.args
            if not self.dependency_cache or str(self.dependency_cache) != a.get("cache"):
                raise ValueError("Use the same --cache as the active project service")
            if self.config != Batch.configuration():
                raise ValueError("Project configuration changed. Restart the service.")
            if (not isinstance(a.get("modules"), list) or not a["modules"] or
                    type(a.get("official")) is not bool or
                    any(type(a.get(k)) is not int or a[k] < 1 for k in ("jobs", "threads"))):
                raise ValueError("Expected modules, compiler choice and positive job and thread counts")
            for worker in self.pool.values():
                worker.tail.result()
            fresh = {}
            before = len(self.pool)
            result = graph.compile_project(self.dependency_cache, list(map(name, a["modules"])),
                                           a["jobs"], a["threads"], official=a["official"],
                                           invalidate=self.invalidate, verified=fresh)
            if not a["official"]:
                self.verified = fresh
                self.lib = Path(result["library"])
                paths = self.env["LEAN_PATH"].split(os.pathsep)
                paths[1] = str(self.lib)
                self.env["LEAN_PATH"] = os.pathsep.join(paths)
                if self.tactic_cache:
                    os.environ["LEAN_PATH"] = self.env["LEAN_PATH"]
            result.update(workers_kept=len(self.pool), workers_closed=before-len(self.pool))
            self.add("compiles", 1)
            j.finish(True, mode="compile", build=result)
        except Exception as e:
            j.finish(False, str(e), mode="compile-error")

    def prepare(self, j):
        if "approach" in j.args or "need" in j.args:
            import coach
            coach.notes(j.args.get("approach"), j.args.get("need"))
        if any(k in j.args for k in ("track", "pivot", "approach", "need")):
            target = j.args.get("track")
            if (j.args.get("op") != "probe" or not isinstance(target, str)
                    or not 0 < len(target.strip()) <= 256 or type(j.args.get("pivot", False)) is not bool):
                raise ValueError("Use probe --track TARGET to keep local history or request a pivot")
        if "inputs" in j.args:
            selected = j.args["inputs"]
            if j.args.get("op") != "check" or not isinstance(selected, list) or not selected:
                raise ValueError("Check takes a nonempty list of declaration names for inputs")
            j.args["inputs"] = list(dict.fromkeys(name(q) for q in selected))
        if "profile_from" in j.args and j.args.get("op") != "focus":
            raise ValueError("Profile one declaration with focus")
        if "suggest" in j.args and (j.args.get("op") != "check" or type(j.args["suggest"]) is not bool):
            raise ValueError("Only check takes a boolean suggest option")
        if j.args.get("op") == "find":
            from premises import Catalog
            queries = j.args.get("queries")
            imports = j.args.get("imports", ["Mathlib"])
            limit = j.args.get("limit", 3)
            if (self.stage_flags is not None or set(j.args) - {"op", "queries", "imports", "limit"}
                    or not isinstance(queries, list) or not 1 <= len(queries) <= 32
                    or not isinstance(imports, list) or not 1 <= len(imports) <= 32
                    or not all(isinstance(s, str) and len(s) <= 256 for s in queries + imports)
                    or type(limit) is not int or not 1 <= limit <= 5):
                raise ValueError("Find takes 1–32 names, 1–32 compiled imports and a limit of 1–5")
            for q in queries:
                # Queries are sent as names in JSON, never as file paths or Lean source.
                name(Catalog.base(q).replace("?", "'").replace("!", "'"))
            j.args.update(queries=list(dict.fromkeys(queries)),
                          modules=["LeanSprintLookup"],
                          text="".join(f"import {name(n)}\n" for n in imports))
        if not isinstance(j.args.get("modules"), list) or not isinstance(j.args.get("axioms", []), list):
            raise ValueError("Expected arrays of module and axiom names")
        modules = list(dict.fromkeys(name(m) for m in j.args["modules"]))
        if not modules:
            raise ValueError("Provide a module name")
        axioms = list(dict.fromkeys(name(n) for n in j.args.get("axioms", [])))
        j.args.update(modules=modules, axioms=axioms)
        if j.args["op"] == "build":
            if "text" in j.args:
                raise ValueError("Build uses saved files only")
            return
        if j.args["op"] not in ("check", "find", "claims", "inspect_imports", "prepare", "probe", "focus",
                               "repair", "solve", "iterate", "combine"):
            raise ValueError("Unknown command")
        if j.args["op"] == "iterate" and type(j.args.get("replay", False)) is not bool:
            raise ValueError("Expected a boolean for replay")
        if self.portable and j.args["op"] == "prepare":
            raise ValueError("Disk images require the indexed Windows worker. Use prime for live imports.")
        if j.args["op"] == "prepare" and (axioms or "text" in j.args):
            raise ValueError("Prepare takes saved module names only")
        if j.args["op"] == "prepare" and type(j.args.get("proofs", False)) is not bool:
            raise ValueError("Expected a boolean for proofs")
        overlay = {}
        if "text" in j.args:
            if len(modules) != 1 or not isinstance(j.args["text"], str):
                raise ValueError("An in-memory edit needs exactly one module")
            overlay[self.src / (modules[0].replace(".", "/") + ".lean")] = j.args["text"]
        if "drafts" in j.args:
            if j.args["op"] != "solve" or not overlay or not isinstance(j.args["drafts"], dict):
                raise ValueError("Draft dependencies require an in-memory solve request")
            for mod, body in j.args["drafts"].items():
                path = self.src / (name(mod).replace(".", "/") + ".lean")
                if path in overlay or path.exists() or not isinstance(body, str):
                    raise ValueError("Draft dependencies must be distinct, unsaved modules")
                overlay[path] = body
        if self.verified and Batch.configuration() != self.config:
            raise ValueError("Project configuration changed. Restart the service.")
        j.batch = Plan(self.cache, self.src, self.lib, modules, overlay, self.verified)
        if j.args["op"] == "check" and j.args.get("requirements"):
            source, _ = j.batch.render([])
            j.source_id = native.digest(repr(j.batch.key()).encode() + b"\0" + source.encode())
        if j.args["op"] == "claims":
            from audit import claim_tests
            if overlay or axioms or self.stage_flags is not None or "through" in j.args:
                raise ValueError("Claim preflight needs saved sources in a project service")
            body, j.args["axioms"], locations = claim_tests(j.args["claims"], j.args.get("definitions"))
            source, j.mapping = j.batch.render([])
            if j.args.get("requirements"):
                j.source_id = native.digest(repr(j.batch.key()).encode() + b"\0" + source.encode())
            offset = source.count("\n")
            j.mapping.update({offset + i: pos for i, pos in locations.items()})
            j.source = source + body
            return
        if j.args["op"] == "inspect_imports":
            # The input is already a Batch.render projection plus the import probe.
            # Wrapping it in another section would discard the entire checked prefix.
            if (not overlay or axioms or self.stage_flags is not None or j.batch.modern
                    or j.batch.order != modules or "through" in j.args):
                raise ValueError("Expected one assembled legacy source with compiled imports")
            j.source, j.mapping = j.args["text"], {}
            return
        if j.args["op"] == "find" and j.batch.order != modules:
            raise ValueError("Find requires compiled imports. Check local draft names in their file.")
        if self.stage_flags is not None:
            j.batch.stage_flags = self.stage_flags[modules[0].split(".")[0]]
            if "trial_source" in j.args:
                from solve import digest
                if (digest(j.batch.files[modules[0]][4]) != j.args["trial_source"] or
                        any(self.verified.get(p.relative_to(self.src)) != signature
                            for p, signature in j.batch.sources.items())):
                    raise ValueError("Draft or dependencies changed. Refresh the project with port.")
        if j.args["op"] == "repair":
            j.source, j.mapping = j.batch.render(axioms)
            return
        through = j.args.get("through")
        profile = None
        if j.args["op"] == "focus":
            if type(through) is not int:
                raise ValueError("Focus needs an integer through line")
            if "profile_from" in j.args or "budget" in j.args:
                profile = j.args.get("profile_from"), j.args.setdefault("budget", 5000)
        elif "through" in j.args:
            raise ValueError("Only focus accepts a through line")
        j.source, j.mapping = j.batch.render(axioms, through=through, profile=profile)
        if j.args["op"] == "probe":
            j.probe = j.tactic_position()

    def build(self, jobs):
        # All previous readers finish before Lake can replace their imports.
        self.clear()
        modules = list(dict.fromkeys(m for j in jobs for m in j.args["modules"]))
        cmd = [*self.lake, "--wfail", "build", *("+" + m for m in modules)]
        self.add("builds", 1)
        self.add("build_requests", len(jobs))
        r = sp.run(cmd, encoding="utf-8", errors="replace", stdout=sp.PIPE, stderr=sp.STDOUT)
        for j in jobs:
            ok, out = not r.returncode, r.stdout
            if ok and j.args["axioms"]:
                inputs = "".join(f"import {m}\n" for m in j.args["modules"])
                inputs += "".join(f"#print axioms {n}\n" for n in j.args["axioms"])
                p = sp.run([*self.lake, "env", "lean", "--stdin", "-DwarningAsError=true"],
                           input=inputs, encoding="utf-8", stdout=sp.PIPE, stderr=sp.STDOUT)
                try:
                    ok, note = report(p.stdout, bool(p.returncode), j.args["axioms"], {})
                    out += note
                except ValueError as e:
                    ok, out = False, out + "\n" + str(e)
            j.finish(ok, out, mode="build", targets=modules)

    def route(self, jobs):
        # Preserve queue order across a compile, including a batch of readers
        # already accepted by the dispatcher in the same scheduling window.
        start = 0
        for i, task in enumerate(jobs):
            if task.args.get("op") in ("compile", "port"):
                if start < i:
                    self.route(jobs[start:i])
                if task.args["op"] == "port":
                    self.port(task)
                else:
                    self.compile(task)
                start = i + 1
        jobs = jobs[start:]
        checks = collections.defaultdict(list)
        offers, builds = [], []
        for j in jobs:
            try:
                if j.args.get("op") == "adopt" and self.stage_flags is not None:
                    offers.append(j)
                elif j.args.get("op") == "build":
                    self.prepare(j)
                    builds.append(j)
                elif j.args.get("op") in ("check", "find", "claims", "inspect_imports", "prepare", "probe",
                                          "focus", "repair", "solve", "iterate", "combine"):
                    if not self.direct and not Path("lake-manifest.json").exists():
                        sp.run([*self.lake, "env", "lean", "--version"], check=True, capture_output=True)
                    self.prepare(j)
                    checks[j.batch.key()].append(j)
                else:
                    raise ValueError("Unknown operation")
            except Exception as e:
                j.finish(False, str(e), mode="input-error")
        for job in offers:
            self.adopt(job, checks)
        # Give resident environments their work before considering eviction.
        # A long file must not strand every free worker behind its queue.
        for key in sorted(checks, key=lambda k: k not in self.pool):
            group = checks[key]
            if key not in self.pool:
                if len(self.pool) >= self.workers:
                    wait([w.tail for w in self.pool.values()], return_when=FIRST_COMPLETED)
                    victim = next(k for k, w in self.pool.items() if w.tail.done())
                    self.pool.pop(victim).close()
                self.pool[key] = Worker(self.cmd, self.slots, self.parallel, self.add, self.env,
                                        portable=self.portable)
            w = self.pool[key]
            self.pool.move_to_end(key)
            w.schedule(group)
        if builds:
            self.build(builds)

    def loop(self):
        while True:
            first = self.queue.get()
            if first is None:
                break
            jobs = list(first)
            deadline = time.perf_counter() + (
                max(0.18, self.window) if first[0].args.get("op") == "build" else self.window
            )
            done = False
            while len(jobs) < 64:
                try:
                    remaining = deadline - time.perf_counter()
                    item = (self.queue.get(timeout=remaining) if remaining > 0
                            else self.queue.get_nowait())
                except Empty:
                    break
                if item is None:
                    done = True
                    break
                jobs.extend(item)
            try:
                self.route(jobs)
            except Exception as e:
                for j in jobs:
                    j.finish(False, str(e), mode="scheduler-error")
            if done:
                break
        self.clear()
