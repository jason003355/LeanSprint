"""Work across a whole unfinished proof project using throwaway declaration imports."""
from __future__ import annotations

import argparse
from contextlib import contextmanager, ExitStack
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import sys
import threading
from tempfile import TemporaryDirectory
import time

import audit
from batch import Batch, name
from broker import Job, Pool, Worker
from from_cache import active, paths
import graph
import regions
import sweep


def path(module):
    return graph.module_path(module).with_suffix(".lean")


def frontier(record, staged):
    """Find the nearest open dependencies, even through completed or unchanged modules."""
    imports = record["imports"]
    order, _, priority = graph.plan(imports, record["targets"])
    waiting, ready, blocked = {}, [], {}
    for module in order:
        deps = set().union(*(waiting[d] for d in imports[module]))
        if path(module) in staged and staged[path(module)] is None:
            if deps:
                blocked[module] = sorted(deps)
            else:
                ready.append(module)
            deps = {module}
        waiting[module] = deps
    return dict(ready=sorted(ready, key=lambda m: (-priority[m], m)), blocked_by=blocked)


def assemble(project, work, record, staged):
    """Copy only the target closure. A replacement always came from a full module preflight."""
    work.mkdir()
    for config in ("lakefile.toml", "lean-toolchain", "lake-manifest.json"):
        shutil.copyfile(project / config, work / config)
    for src in record["inputs"]:
        relative = Path(src)
        dest = work / relative
        dest.parent.mkdir(exist_ok=True, parents=True)
        if relative in staged:
            if staged[relative] is None:
                raise ValueError(f"Still working on {relative}")
            dest.write_text(staged[relative], encoding="utf-8", newline="\n")
        else:
            shutil.copyfile(project / relative, dest)


def verify(work, dest, lean, dirs, targets, jobs, *, replay=None, follow=None, claims=None):
    """Strict build from the assembled sources. Never import the provisional library."""
    driver, cache = replay if replay else (lean, None)
    result = graph.build(work, driver, dirs, targets, jobs=jobs, dest=dest, cache=cache, follow=follow)
    marker = (dest / "inputs.json").read_bytes()
    record = json.loads(marker)
    env = dict(os.environ, LEAN_SYSROOT=str(dirs[0].parents[1]),
               LEAN_PATH=os.pathsep.join(map(str, [dirs[0], dest, *dirs[2:]])))
    env.pop(regions.VARIABLE, None)
    env.pop(regions.TABLES, None)
    if replay:
        audit_result = audit.kernel_replay(lean, [dirs[0], dest, *dirs[2:]], targets, record)
    else:
        audit_result = audit.project_axioms(lean, env, targets, record["units"])
    if claims is not None:
        import contextlib
        missing = sorted({r["module"] for r in claims} - record["units"].keys())
        modern = {m for m in record["units"] if str(graph.module_path(m).with_suffix(".olean.private"))
                  in record["outputs"]}
        with contextlib.redirect_stdout(sys.stderr):
            matches = not missing and not audit.check_imports(claims, jobs, lean, env, modern, announce=False)
        audit_result["claim_check"] = dict(ok=matches, requested=len(claims), missing_modules=missing)
        audit_result["ok"] = audit_result["ok"] and matches
    if marker != (dest / "inputs.json").read_bytes() or not active(work, dest):
        raise ValueError("Source or dependencies changed during the audit")
    audit_result.update(compiled=result["compiled"], reused=result["reused"])
    return audit_result


def validate_options(project, targets, cache, out, donor, plans, jobs, budget):
    if jobs < 1:
        raise ValueError("Use a positive job count")
    if type(budget) is not int or not 1 <= budget <= 200000:
        raise ValueError("Use 1 to 200000 Lean heartbeats per trial")
    if out.exists():
        raise FileExistsError(f"Choose a new output directory: {out}")
    if donor is not None and (not donor.exists() or donor.resolve() == project):
        raise ValueError("Supply a distinct prior version as the donor")
    sweep.plan_directories(plans)
    if any(out.is_relative_to(project / lib) for lib in graph.options(project)):
        raise ValueError("Keep the output outside the Lean source subtrees")
    return tuple(dict.fromkeys(map(name, targets))), cache.resolve(), jobs


def donor_digest(donor):
    if donor is None:
        return None
    return graph.key([(str(p), graph.fingerprint(p)) for p in sweep.sources(donor.resolve())])


def runtime(worker):
    scripts = sorted(Path(__file__).resolve().parent.glob("*.py"))
    return graph.key("port-1", str(Path.cwd()), graph.fingerprint(worker.binary),
                     [(p.name, graph.fingerprint(p)) for p in scripts])


@dataclass
class Snapshot:
    """A private draft library and its tentative answers. Never an official build input."""
    library: Path
    record: dict
    previous: dict
    strategy: tuple
    runtime: str

    def save(self, out):
        with TemporaryDirectory(dir=out) as tmp:
            root = Path(tmp) / "state"
            shutil.copytree(self.library, root / "declarations")
            data = dict(previous=self.previous, strategy=self.strategy, runtime=self.runtime)
            sweep.write(root / "state.json", dict(data, digest=graph.key(self.record, data)))
            root.rename(out / "checkpoint")

    @classmethod
    def load(cls, out):
        root = out.resolve() / "checkpoint"
        library = root / "declarations"
        record = json.loads((library / "inputs.json").read_text("utf-8"))
        data = json.loads((root / "state.json").read_text("utf-8"))
        if (not record.get("provisional") or data.pop("digest", None) != graph.key(record, data)):
            raise ValueError("Invalid draft checkpoint")
        return cls(library, record, data["previous"], tuple(data["strategy"]), data["runtime"])

    def copy(self, module, target):
        # Only copy the parts listed under this fresh module name. The
        # checkpoint is never an import directory, even for another draft.
        base = graph.module_path(module)
        expected = {}
        for ext in graph.PARTS:
            relative = base.with_suffix(ext)
            if str(relative) in self.record["outputs"]:
                expected[ext] = self.record["outputs"][str(relative)]
                shutil.copyfile(self.library / relative, target.with_suffix(ext))
        if ".olean" not in expected or graph.parts(target) != expected:
            raise ValueError(f"Invalid draft checkpoint for {module}")
        return expected


def reuse(previous, request):
    cache = previous.get(request["modules"][0])
    if cache:
        source, original, exported, result = cache
        if source == sweep.digest(request["text"]) and request.get("plan", {}) in (original, exported):
            return dict(result, attempts=0)
    return None


class FirstPass:
    """Compile each draft once and solve it in the same Lean process."""
    inspect_all = False
    pipeline = True

    def __init__(self, out, donor, plans, strategy, start, prior):
        self.live = None
        self.out, self.donor, self.folders = out, donor, sweep.plan_directories(plans)
        self.strategy = strategy
        self.start = start
        self.opened = None
        self.lock = threading.Lock()
        self.entries, self.staged, self.previous = {}, {}, {}
        self.declaration_errors = {}
        self.waiting = {}
        self.searching, self.delayed = set(), {}
        self.prior = prior
        self.reused = 0

    def restore(self, module, target, imports):
        lines = self.prior.record["holes"].get(module, [])
        if lines:
            if self.prior.strategy != self.strategy:
                return None, []
            relative = path(module)
            text = relative.read_text("utf-8-sig")
            query = sweep.request(module, relative, text, self.folders, self.donor, *self.strategy[1:])
            answer = reuse(self.prior.previous, query)
            if answer is None:
                return None, []
        found = self.prior.copy(module, target)
        if lines:
            self.publish(module, imports, query, answer, restored=True)
        return found, lines

    @contextmanager
    def __call__(self, module, flags, lib, env, imports):
        relative = path(module)
        text = relative.read_text("utf-8-sig")
        pool = self.pool
        worker = Worker(pool.cmd, pool.slots, pool.parallel, pool.add, env, portable=pool.portable)
        try:
            lines = worker.stage(text, module, flags, (lib / relative).with_suffix(".olean"))
            # Lean has closed the provisional output. Search uses the same
            # process and an in-memory copy, and never rewrites that output.
            if lines:
                with self.lock:
                    self.searching.add(module)
            yield lines
            if not lines:
                return
            # Dependencies already compiled by the scheduler are immutable here.
            # The target source is still checked against its fingerprint on return.
            batch = Batch(Path("."), lib, [module], use_built=True)
            batch.stage_flags = flags
            source, mapping = batch.render([])
            if source != text:
                raise ValueError(f"Source changed before proof search in {module}")
            query = sweep.request(module, relative, text, self.folders, self.donor, *self.strategy[1:])
            job = Job(dict(query, axioms=[]), batch=batch, source=text, mapping=mapping)
            worker.run([job])
            answer = job.future.result()
            if self.live and answer.get("pending") and self.pool.offer(batch.key(), worker):
                worker = None  # The live pool now owns this process.
        finally:
            if worker is not None:
                worker.close()
        self.publish(module, imports, query, answer)

    def publish(self, module, imports, query, answer, *, restored=False):
        relative, text = path(module), query["text"]
        with self.lock:
            self.reused += int(restored)
            if not self.entries:
                self.out.mkdir(parents=True, exist_ok=False)
            row = sweep.export(self.out, relative, query, answer)
            self.entries[module] = row
            self.staged[relative] = sweep.rewrite(text, answer["edits"]) if row["complete"] else None
            if not row["errors"]:
                self.previous[module] = memo(query, answer)
            # Search can finish in any order. Keep the stream topological:
            # no child is advertised before the relevant parent reports exist.
            self.searching.add(module)
            self.announce(module, imports)

    def announce(self, first, imports):
        ready = [first]
        while ready:
            module = ready.pop()
            stack = [module]
            while stack:
                n = stack[-1]
                if n != module and n in self.searching:
                    self.delayed.setdefault(n, []).append(module)
                    break
                missing = [p for p in imports[n] if p not in self.waiting]
                if missing:
                    stack.extend(missing)
                else:
                    self.waiting[n] = set().union(*(self.waiting[p] for p in imports[n]))
                    stack.pop()
            if stack:
                continue
            self.searching.remove(module)
            ready.extend(self.delayed.pop(module, ()))
            row = self.entries[module]
            parents = sorted(self.waiting[module])
            elapsed = round(time.perf_counter() - self.start, 3)
            if not row["complete"]:
                self.waiting[module] = {module}
                if row.get("positions") and self.opened is None:
                    self.opened = elapsed
            # One append per complete report. Readers ignore an unfinished final line.
            if self.live and not row["errors"]:
                with self.pool.lock:
                    self.pool.ready[module] = row["source_sha256"]
            with (self.out / "stream.jsonl").open("a", encoding="utf-8", newline="\n") as f:
                print(json.dumps(dict(entry=row, waiting_on=parents, seconds=elapsed, live=self.live),
                                 ensure_ascii=False), file=f)

    def finish(self, order):
        if self.searching or self.delayed:
            raise ValueError("Incomplete draft search reports")
        rows = [self.entries[".".join(p.with_suffix("").parts)] for p in order]
        summary = sweep.summarize(rows, self.start, self.staged)
        if not rows:
            self.out.mkdir(parents=True, exist_ok=False)
            summary.update(complete=0, errors=0, skipped=0, remaining=0, attempts=0)
        if self.declaration_errors:
            summary["declaration_errors"] = self.declaration_errors
            summary["errors"] += len(self.declaration_errors)
        sweep.write(self.out / "summary.json", dict(summary, modules=rows))
        return summary


def memo(request, result):
    return result["source_sha256"], request.get("plan", {}), sweep.body_plan(result)[0], result


class Workspace:
    """One immutable declaration graph and a replaceable set of proof proposals."""

    def __init__(self, key, portable, first, owner, *, allow_complete=False):
        self.key = key
        targets, cache, jobs = key
        self.project = project = Path.cwd()
        self.config = graph.config_hash(project)
        self.lean, self.dirs = paths(project, cache)
        driver = self.lean if portable else graph.private_driver(self.lean, self.dirs, cache)
        self.compiler = driver, None if portable else cache
        self.previous = first.previous
        self.strategy = first.strategy
        with ExitStack() as stack:
            self.temp = Path(stack.enter_context(TemporaryDirectory(prefix="leansprint-port-")))
            self.library = self.temp / "declarations"
            drafts, checked = {}, {}
            self.dirs[1] = self.library
            self.pool = first.pool = Pool(workers=jobs, cache=cache, portable=portable,
                                          sketch=(self.lean, self.dirs, checked))
            stack.callback(self.pool.close)
            if owner is not None:
                import trial
                first.live = stack.enter_context(trial.register(owner, self.pool))
            self.live = first.live
            self.runtime = runtime(self.pool)
            if first.prior and self.runtime != first.prior.runtime:
                raise ValueError("The checkpoint requires the same project, Lean worker and scripts")
            print("Checking declarations and proofs together", file=sys.stderr, flush=True)
            self.build = graph.build(project, driver, self.dirs, list(targets), jobs=jobs,
                                     dest=self.library, cache=None if portable else cache,
                                     drafts=drafts, verified=checked, stage=first)
            if not allow_complete and not drafts and not first.declaration_errors:
                raise ValueError("No declarations with Lean-reported placeholders in this target graph")
            self.record = json.loads((self.library / "inputs.json").read_text("utf-8"))
            _, _, priority = graph.plan(self.record["imports"], targets)
            self.order = [path(n) for n in sorted(drafts, key=lambda n: (-priority[n], n))]
            self.stack = stack.pop_all()

    def close(self):
        self.stack.close()

    def snapshot(self):
        return Snapshot(self.library, self.record, self.previous, self.strategy, self.runtime)

    def current(self):
        return (self.config == graph.config_hash(self.project)
                and active(self.project, self.library, provisional=True))

    def batch(self, message):
        """Never read cached verdicts from an editable plan folder."""
        requests = message["requests"]
        missing, replies = [], [None] * len(requests)
        for i, request in enumerate(requests):
            replies[i] = reuse(self.previous, request)
            if replies[i] is None:
                missing.append(i)
            else:
                self.reused += 1
        if missing:
            response = self.pool.request(op="batch", requests=[requests[i] for i in missing])
            if len(response.get("results", [])) != len(missing):
                raise ValueError(response.get("output", "Incomplete draft response"))
            for i, result in zip(missing, response["results"]):
                replies[i] = result
                if result.get("mode") == "solve" and (result["ok"] or result["remaining"]):
                    request = requests[i]
                    self.previous[request["modules"][0]] = memo(request, result)
        return dict(results=replies)

    def solve(self, out, donor, plans, strategy, start, first, checkpoint, replay, claims=None):
        targets, _, jobs = self.key
        self.reused = 0
        if first is None:
            _, split, budget, fix = strategy
            if self.strategy != strategy:
                self.previous.clear()
                self.strategy = strategy
            staged = dict.fromkeys(self.order)
            summary = sweep.run(self.project, out, donor=donor, plans=plans, split=split, budget=budget, fix=fix,
                                send=self.batch, staged=staged)
        else:
            self.reused = first.reused
            staged = first.staged
            summary = first.finish(self.order)
        if not self.current() or donor_digest(donor) != strategy[0]:
            raise ValueError("Draft project or proof donor changed during search")
        status = dict(summary, scope="provisional_proofs", modules=self.build["modules"], live=self.live,
                      reused=self.build["reused"], first_open_s=first.opened if first else None,
                      resumed=bool(first and first.prior), checkpoint=checkpoint,
                      warm=first is None, reused_drafts=self.reused, searched=len(staged)-self.reused,
                      compile_and_search_s=summary["seconds"], **frontier(self.record, staged))
        if self.record.get("declaration_errors"):
            # Even a complete set of proposals here covers only a partial graph.
            status.update(ok=False, scope="incomplete_draft", deferred=self.record["deferred"])
        elif status["complete"] == len(staged):
            with TemporaryDirectory(dir=out) as tmp:
                work = Path(tmp) / "project"
                assemble(self.project, work, self.record, staged)
                mode = "upstream kernel replay" if replay else "the upstream compiler"
                print(f"Checking the assembled project with {mode}", file=sys.stderr, flush=True)
                check = verify(work, Path(tmp) / "strict", self.lean, self.dirs, list(targets), jobs,
                               replay=self.compiler if replay else None, claims=claims)
                status.update(audit=check, scope=check["scope"], ok=check["ok"])
                if status["ok"]:
                    if not self.current():
                        raise ValueError("Draft project changed during verification")
                    work.rename(out / ("replayed" if replay else "project"))
        if checkpoint:
            self.snapshot().save(out)
        status.update(seconds=round(time.perf_counter()-start, 3))
        # Readers switch from the append-only stream to the final report as
        # soon as this marker appears. Publish only a complete JSON document.
        with TemporaryDirectory(dir=out) as directory:
            marker = Path(directory) / "port.json"
            sweep.write(marker, status)
            marker.rename(out / marker.name)
        return status


def run(targets, cache, out, *, donor=None, plans=None, split=False, jobs=3, budget=8000,
        portable=False, owner=None, checkpoint=False, resume=None, replay=False, fix=False, claims=None,
        allow_complete=False):
    start = time.perf_counter()
    out = out.resolve()
    key = validate_options(Path.cwd(), targets, cache, out, donor, plans, jobs, budget)
    strategy = donor_digest(donor), split or fix, budget, fix
    old = owner.workspace if owner is not None else None
    if resume is None and old and old.key == key and old.build["ok"] and old.current():
        return old.solve(out, donor, plans, strategy, start, None, checkpoint, replay, claims)
    prior = Snapshot.load(resume) if resume else old.snapshot() if old else None
    first = FirstPass(out, donor, plans, strategy, start, prior)
    session = Workspace(key, portable, first, owner, allow_complete=allow_complete)
    try:
        result = session.solve(out, donor, plans, strategy, start, first, checkpoint, replay, claims)
        if owner is not None:
            owner.release_workspace()
            owner.workspace = session
        return result
    finally:
        if owner is None or owner.workspace is not session:
            session.close()


def command(args):
    from engine import addresses, call
    isolated = vars(args).pop("isolated")
    if isolated or not addresses()[1].exists():
        return run(**vars(args))
    data = {key: str(value.resolve()) if isinstance(value, Path) else value
            for key, value in vars(args).items()}
    data["plans"] = [str(p.resolve()) for p in sweep.plan_directories(args.plans)]
    response = call(dict(op="port", **data))
    if not response["ok"]:
        raise ValueError(response["output"])
    return response["report"]


def main(argv):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("targets", nargs="+", help="Root modules of the draft checkout")
    cli.add_argument("--cache", required=True, type=Path, help="Matching built dependency cache")
    cli.add_argument("--out", required=True, type=Path, help="New results directory")
    cli.add_argument("--from", dest="donor", type=Path, help="Trusted previous sources")
    cli.add_argument("--plans", type=Path, action="append", help="A plan directory. Repeat in preference order.")
    cli.add_argument("--split", action="store_true")
    cli.add_argument("--fix", action="store_true", help="Try repairs inside proposed proofs, including outlines")
    cli.add_argument("--checkpoint", action="store_true", help="Save private draft state under the new output")
    cli.add_argument("--replay", action="store_true",
                     help="Request upstream kernel replay of a strict private build. Writes OUT/replayed.")
    cli.add_argument("--resume", type=Path, help="Reuse unchanged units from a trusted prior checkpoint output")
    cli.add_argument("--isolated", action="store_true",
                     help="Check a branch in a separate temporary graph while a service is busy")
    cli.add_argument("--jobs", type=int, default=3)
    cli.add_argument("--budget", type=int, default=8000, help="Lean heartbeats per speculative trial")
    cli.add_argument("--portable", action="store_true", help="Use upstream Lean for draft imports and lean --run")
    status = command(cli.parse_args(argv))
    print(json.dumps({k: v for k, v in status.items() if k != "blocked_by"}, ensure_ascii=False))
    return int(not status["ok"])
