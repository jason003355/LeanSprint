"""Dependency-aware private builds for pure Lean proof modules in a pinned Lake project."""
from __future__ import annotations

from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
import errno
import hashlib
import heapq
import json
import os
from pathlib import Path
from queue import Empty, SimpleQueue
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import threading
import time

from batch import DeclarationError, name, stamp
from from_cache import active, fingerprint, library, paths, verify_files
import native

BASE = Path.home() / ".leansprint" / "modules"
PARTS = (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig")


def key(*values):
    return hashlib.sha256(json.dumps(values, separators=(",", ":")).encode()).hexdigest()


def module_path(module):
    return Path(*name(module).split("."))


def dependency_stamp(roots):
    """Detect replaced external libraries even when their manifest is unchanged."""
    h = hashlib.sha256()
    def visit(directory):
        with os.scandir(directory) as it:
            entries = sorted(it, key=lambda e: e.name)
        for e in entries:
            if e.is_dir(follow_symlinks=False):
                visit(e.path)
            elif e.name.endswith(PARTS):
                st = e.stat()
                h.update(json.dumps((e.path, st.st_size, st.st_mtime_ns)).encode())
    for root in roots:
        visit(root)
    return h.hexdigest()


def options(project):
    # Plain single-root proof projects with per-library Lean options.
    import tomllib
    config = tomllib.loads((project / "lakefile.toml").read_text("utf-8-sig"))
    settings = {}
    def flags(obj):
        if any(obj.get(k) for k in ("moreLeanArgs", "weakLeanArgs", "plugins", "dynlibs")):
            raise ValueError("Use Lake for projects with custom arguments or plugins")
        result = []
        for k, v in obj.get("leanOptions", {}).items():
            if type(v) not in (bool, str, int):
                raise ValueError(f"Unsupported Lean option {k}")
            result.append(f"-D{k}=" + (str(v).lower() if type(v) is bool else str(v)))
        return result
    for lib in config.get("lean_lib", []):
        if lib.get("srcDir", ".") != "." or config.get("srcDir", ".") != ".":
            raise ValueError("Private module builds require sources in the project root")
        for root in lib.get("roots", [lib["name"]]):
            name(root)
            if "." in root or root in settings:
                raise ValueError("Use disjoint top-level library names")
            settings[root] = flags(config) + flags(lib)
    if not settings:
        raise ValueError("Expected at least one lean_lib in lakefile.toml")
    return settings


def scan(project, roots, lean, env):
    files = {}
    for root in roots:
        top = project / root
        for path in [top.with_suffix(".lean"), *sorted(top.rglob("*.lean"))]:
            if path.is_file():
                if not path.resolve().is_relative_to(project):
                    raise ValueError("External source tree in private build")
                files[name(".".join(path.relative_to(project).with_suffix("").parts))] = path
    if not files:
        raise ValueError("Empty source tree")
    meta = {n: stamp(f) for n, f in files.items()}
    hashes = {n: fingerprint(f) for n, f in files.items()}
    graph, private = headers(project, roots, lean, env, files, files)
    return files, hashes, meta, graph, private


def headers(project, roots, lean, env, files, selected):
    # One invocation of Lean's own header parser, including public/meta/all imports.
    payload = "".join(f.relative_to(project).as_posix() + "\n" for f in selected.values())
    proc = sp.run([lean, "-j4", "--deps-json", "--stdin"], input=payload, cwd=project,
                  env=env, encoding="utf-8", capture_output=True, timeout=300)
    if proc.returncode:
        raise ValueError(proc.stderr or proc.stdout or "Lean header scan failed")
    entries = json.loads(proc.stdout)["imports"]
    if len(entries) != len(selected):
        raise ValueError("Incomplete Lean header scan")
    graph, private, problems = {}, {}, []
    for mod, row in zip(selected, entries):
        if row["errors"]:
            problems.append(f"{mod}: {row['errors']}")
            continue
        header = row["result"]
        deps = dict.fromkeys(item["module"] for item in header["imports"])
        missing = [d for d in deps if d.split(".")[0] in roots and d not in files]
        if missing:
            problems.append(f"Missing local dependencies of {mod}: {missing}")
        graph[mod] = [d for d in deps if d in files]
        # Non-module sources can see every private dependency. An explicit
        # 'import all' also needs a key covering the full private closure.
        private[mod] = {i["module"] for i in header["imports"]
                        if not header["isModule"] or i["importAll"]}
    if problems:
        raise ValueError("\n".join(problems))
    return graph, private


def plan(graph, targets):
    """Topological order and longest distance to a requested result."""
    order, seen, visiting = [], set(), set()
    pending = [(n, False) for n in reversed(targets)]
    while pending:
        n, leaving = pending.pop()
        if leaving:
            visiting.remove(n)
            seen.add(n)
            order.append(n)
            continue
        if n in visiting:
            raise ValueError(f"Import cycle through {n}")
        if n in seen:
            continue
        if n not in graph:
            raise ValueError(f"No such local module: {n}")
        visiting.add(n)
        pending.append((n, True))
        pending.extend((d, False) for d in reversed(graph[n]))
    priority = {n: 1 for n in order}
    children = defaultdict(list)
    for n in reversed(order):
        for d in graph[n]:
            priority[d] = max(priority[d], priority[n] + 1)
            children[d].append(n)
    return order, children, priority


def dispatch(graph, order, children, priority, jobs, compile_one, *, problems=None, pipeline=False,
             delayed=(), receive=None):
    """Treat an unfinished source as one more dependency. It never occupies a job."""
    waiting = set(delayed)
    if not waiting.issubset(order) or (waiting and not receive):
        raise ValueError("Invalid pending sources")
    left = {n: len(graph[n]) + (n in waiting) for n in order}
    ready = [(-priority[n], n) for n in order if not left[n]]
    heapq.heapify(ready)
    running, released, hits, built = set(), set(), [], []
    events = SimpleQueue()

    def run(n):
        if pipeline:
            return compile_one(n, lambda: events.put((n, None)))
        return compile_one(n)

    def release(n):
        left[n] -= 1
        if not left[n]:
            heapq.heappush(ready, (-priority[n], n))

    poll = 0
    with ThreadPoolExecutor(jobs) as pool:
        while ready or running or receive:
            if receive and time.monotonic() >= poll:
                arrivals, closed = receive(len(hits), len(built))
                for n in arrivals:
                    if n not in waiting:
                        raise ValueError(f"Unexpected or duplicate source for {n}")
                    waiting.remove(n)
                    release(n)
                if closed:
                    if waiting:
                        raise ValueError("Unfinished sources at end of scan")
                    receive = None
                poll = time.monotonic() + 0.5
            while ready and len(running) < jobs:
                _, n = heapq.heappop(ready)
                running.add(n)
                pool.submit(run, n).add_done_callback(lambda f, n=n: events.put((n, f)))
            if not running and not receive:
                break
            try:
                timeout = max(0, poll - time.monotonic()) if receive else None
                n, future = events.get(timeout=timeout)
            except Empty:
                continue
            if future is None:
                released.add(n)
            else:
                running.remove(n)
                try:
                    reused = future.result()
                except DeclarationError as exc:
                    if problems is None or n in released:
                        raise
                    # A failed declaration never releases a dependent.
                    problems[n] = str(exc)[:4000]
                    continue
                (hits if reused else built).append(n)
                if n in released:
                    continue
            for child in children[n]:
                release(child)
    if not problems and len(hits) + len(built) != len(order):
        raise ValueError("Incomplete project traversal")
    return hits, built


def parts(base):
    return {ext: fingerprint(base.with_suffix(ext)) for ext in PARTS if base.with_suffix(ext).is_file()}


def restore(entry, target, identity):
    if not entry.exists():
        return None
    record = json.loads((entry / "record.json").read_text("utf-8"))
    found = parts(entry / "blob")
    if record != {"id": identity, "files": found} or ".olean" not in found:
        raise ValueError(f"Invalid compiled module in {entry}")
    for ext in found:
        shutil.copyfile(entry / ("blob" + ext), target.with_suffix(ext))
    return found


def store(entry, target, identity):
    entry.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=entry.parent, prefix="unit-") as tmp:
        pack = Path(tmp) / "data"
        pack.mkdir()
        found = parts(target)
        if ".olean" not in found:
            raise ValueError("Compiler did not produce an olean")
        for ext in found:
            shutil.copyfile(target.with_suffix(ext), pack / ("blob" + ext))
        (pack / "record.json").write_text(json.dumps(dict(id=identity, files=found)), "utf-8")
        try:
            pack.rename(entry)
        except OSError as exc:
            # A concurrent build can publish this unit first. POSIX may
            # report ENOTEMPTY for a rename onto the winning directory.
            if exc.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                raise
            winner = json.loads((entry / "record.json").read_text("utf-8"))
            if winner != {"id": identity, "files": found} or found != parts(entry / "blob"):
                raise ValueError(f"Conflicting output for {entry.name}") from exc
    return found


def interfaces(module, outputs, imports, full_imports):
    """Hash actual Lean exports, including transitive re-exports and executable code."""
    full = key(module, outputs, full_imports)
    if ".olean.private" not in outputs:
        return full, full
    # In module mode the command-line elaborator imports the exported level,
    # including Lean's exported axiom table. Keep both IR parts in that key.
    # Do not infer equivalence from source positions or statement spelling.
    public = {k: v for k, v in outputs.items() if k not in (".olean.private", ".olean.server")}
    return key(module, public, imports), full


def config_hash(project):
    return key(*[fingerprint(project / f) for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json")])


def prior_build(dest, order, flavor):
    if not dest.exists():
        return {}
    if dest.is_symlink() or not (dest / "inputs.json").is_file():
        raise ValueError("Unexpected private library directory")
    record = json.loads((dest / "inputs.json").read_text("utf-8"))
    # A growing branch can publish new units alongside its existing imports.
    # If any old module drops out, build a fresh tree so it cannot shadow imports.
    units = set(record.get("units", {}))
    if record.get("graph") != flavor or not units or not units.issubset(order):
        return {}
    if len(units) < len(order) and output_paths(dest) != set(record["outputs"]):
        raise ValueError("Invalid private library output before extending the graph")
    return record


def output_paths(dest):
    return {str(Path(directory).relative_to(dest) / f)
            for directory, _, names in os.walk(dest) for f in names if f.endswith(PARTS)}


def large_change(previous, order, hashes):
    """Amortize full package verification over a large wave of source edits."""
    if not previous:
        return len(order) >= 32
    return sum(previous["inputs"].get(str(module_path(n).with_suffix(".lean"))) != hashes[n]
               for n in order) >= 64


def unchanged(project, dest, flavor, targets, config, verified):
    """Prove the last build still applies without starting Lean or writing a new manifest."""
    marker = dest / "inputs.json"
    if dest.is_symlink() or not marker.is_file():
        return None
    initial = marker.read_bytes()
    record = json.loads(initial)
    if (record.get("graph") != flavor or record["targets"] != targets or
            record.get("provisional") or "depth" not in record):
        return None
    units = record["units"]
    if (not units or not set(targets).issubset(units) or
            set(record["inputs"]) != {str(module_path(n).with_suffix(".lean")) for n in units}):
        raise ValueError("Incomplete private library manifest")
    sources = verify_files(project, record["inputs"], check_stamps=True)
    if None in sources.values():
        return None
    # Detect extra parts (e.g. a private body in a formerly legacy module)
    # as well as missing files or byte changes with the same timestamp.
    outputs = record["outputs"]
    if (output_paths(dest) != set(outputs) or
            any(str(module_path(n).with_suffix(".olean")) not in outputs for n in units) or
            None in verify_files(dest, outputs).values()):
        raise ValueError("Invalid private library output in previous build")
    if (marker.read_bytes() != initial or config_hash(project) != config or
            any(stamp(project / rel) != saved for rel, saved in sources.items())):
        raise ValueError("Inputs changed during build validation")
    if verified is not None:
        verified.update({Path(k): s for k, s in sources.items()})
    return record


def replace_unit(new, current, backup, rollback, outputs, invalidate):
    """Only the exclusive builder can publish. Dependents wait for the whole unit."""
    backup.parent.mkdir(parents=True, exist_ok=True)
    current.parent.mkdir(parents=True, exist_ok=True)
    for ext in PARTS:
        src, dst, prev = (p.with_suffix(ext) for p in (new, current, backup))
        if ext in outputs and dst.is_file() and fingerprint(dst) == outputs[ext]:
            # Leave identical public artifacts in place. Importers can keep
            # both their memory mappings and their input timestamps.
            continue
        if not dst.exists() and ext not in outputs:
            continue
        if invalidate:
            invalidate(current.with_suffix(".olean"), ext)
        if dst.exists():
            dst.replace(prev)
            rollback.callback(prev.replace, dst)
        if src.exists():
            src.replace(dst)
            rollback.callback(dst.replace, src)


def draft_messages(module, stdout):
    """Allow exactly Lean's hasSorry diagnostic in the throwaway declaration graph."""
    pending = []
    for line in stdout.splitlines():
        if not line.strip():
            continue
        try:
            row = json.loads(line)
        except ValueError as e:
            raise ValueError(f"Unexpected compiler output in {module}: {line[:500]}") from e
        if isinstance(row, dict) and row.get("severity") == "information":
            continue
        if (not isinstance(row, dict) or row.get("severity") != "warning"
                or row.get("kind") != "hasSorry"):
            raise ValueError(f"{module}: {line[:2000]}")
        pending.append(row["pos"]["line"])
    return pending


def build(project, exe, dirs, targets, *, jobs=3, threads=4, store_root=None, dest=None,
          cache=None, log=None, invalidate=None, verified=None, drafts=None, stage=None, follow=None):
    """Produce a complete private library, retaining each successful module across runs."""
    if not targets or jobs < 1 or threads < 1:
        raise ValueError("Supply targets, positive job and thread counts")
    if follow is not None and (dest is None or dest.exists() or drafts is not None or cache is not None):
        raise ValueError("Live verification requires a fresh upstream library")
    if drafts is not None and (dest is None or dest.exists() or invalidate is not None or drafts):
        raise ValueError("Drafts require a fresh isolated directory and an empty result map")
    if stage is not None and drafts is None:
        raise ValueError("In-process proof search requires isolated drafts")
    project = project.resolve()
    store_root = store_root or BASE
    started = time.perf_counter()
    config = config_hash(project)
    flags = options(project)
    import regions
    root = dirs[0].parents[1]
    env = dict(os.environ, LEAN_NUM_THREADS=str(threads), LEAN_SYSROOT=str(root))
    packed = regions.enabled(root, cache, env)
    dest = dest or library(project, dirs, compiled=True)
    dest.parent.mkdir(parents=True, exist_ok=True)
    externals = [dirs[0], *dirs[2:]]
    snapshot = dependency_stamp(externals)
    flavor = key("leansprint-graph-2", config, fingerprint(exe), snapshot, threads)
    resumed = stage.prior.record if stage is not None and stage.prior else {}
    if resumed and resumed["graph"] != key("sketch", flavor):
        raise ValueError("Draft compiler, configuration or external dependencies changed")
    if drafts is None and (old := unchanged(project, dest, flavor, targets, config, verified)):
        elapsed = round(time.perf_counter() - started, 3)
        return dict(ok=True, scope="private_modules", library=str(dest), modules=len(old["units"]),
                    reused=len(old["units"]), compiled=0, depth=old["depth"], packed=packed, indexes=0,
                    scan_s=elapsed, seconds=elapsed, unchanged=True)
    with (TemporaryDirectory(dir=dest.parent, prefix="modules-") as tmp,
          ExitStack() as inputs_in_use, ExitStack() as rollback):
        # A streamed draft lives in a fresh, private workspace. Keep its
        # paths stable for readers already working on finished branches.
        streaming = stage is not None and stage.live
        staging = dest if streaming else Path(tmp) / "lib"
        staging.mkdir()
        env["LEAN_PATH"] = os.pathsep.join(map(str, [dirs[0], staging, *dirs[2:]]))
        files, hashes, meta, graph, private = scan(project, flags, exe, env)
        order, children, priority = plan(graph, list(dict.fromkeys(map(name, targets))))
        if streaming:
            verified.update({files[n].relative_to(project): meta[n] for n in order})
        previous = {} if streaming else prior_build(dest, order, flavor)
        lib = dest if previous else staging
        tables = (dest.parent if streaming else Path(tmp)) / "indexes"
        share_on_miss = packed and large_change(previous or resumed, order, hashes)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [dirs[0], lib, *dirs[2:]]))
        signatures, units, outputs = {}, {}, {}
        publish_lock = threading.Lock()
        scan_s = time.perf_counter() - started

        pipeline = getattr(stage, "pipeline", False)

        def compile_source(n, module, target, entry, ident, tasks):
            nonlocal share_on_miss
            if stamp(files[n]) != meta[n] or config_hash(project) != config:
                raise ValueError(f"Input changed before compiling {n}")
            # Restoring an entire checkout from the unit store should never
            # hash the multi-gigabyte pack. Install indexes at the first miss.
            with publish_lock:
                if share_on_miss:
                    inputs_in_use.enter_context(regions.share(env, snapshot, tables))
                    share_on_miss = False
            provisional = drafts is not None and re.search(
                r"\b(?:admit|sorry)\b", files[n].read_text("utf-8-sig"))
            options = flags[n.split(".")[0]]
            if stage is not None and (provisional or stage.inspect_all):
                result = stage(n, options, lib, env, graph)
                lines = tasks.enter_context(result) if pipeline else result
            else:
                checking = ["--json", "-DwarningAsError=false", "-Dwarn.sorry=true"] if provisional else [
                    "-DwarningAsError=true"]
                cmd = [exe, f"-j{threads}", *options, *checking,
                       module.with_suffix(".lean"), "-o", target.with_suffix(".olean")]
                proc = sp.run(cmd, cwd=project, env=env, encoding="utf-8", errors="replace",
                              stdout=sp.PIPE, stderr=sp.STDOUT, timeout=900)
                if proc.returncode:
                    error = f"{n} failed ({proc.returncode})\n{proc.stdout[-4000:]}"
                    if proc.returncode == 1 and drafts is not None:
                        raise DeclarationError(error)
                    raise ValueError(error)
                lines = draft_messages(n, proc.stdout) if provisional else []
            if stamp(files[n]) != meta[n] or fingerprint(files[n]) != hashes[n]:
                raise ValueError(f"Input changed during compilation of {n}")
            if lines:
                with publish_lock:
                    drafts[n] = lines
            # A draft can consume an exact, strictly built input. No unit in
            # its graph may ever be inserted into the reusable module store.
            found = parts(target) if drafts is not None else store(entry, target, ident)
            if ".olean" not in found:
                raise ValueError(f"Missing compiled module {n}")
            if log:
                with publish_lock:
                    log(n)
            return found

        def compile_one(n, release=None):
            # Leave the context only after publishing this unit's exact signature.
            with ExitStack() as tasks:
                return assemble(n, tasks, release)

        def assemble(n, tasks, release):
            module = module_path(n)
            target = staging / module
            # The scheduler starts this node only after all of its parents'
            # artifacts are available. Stop invalidation at a byte-identical API.
            imports = [signatures[d][d in private[n]] for d in graph[n]]
            full_imports = [signatures[d][1] for d in graph[n]]
            ident = key(flavor, n, hashes[n], imports)
            entry = store_root / ident[:2] / ident
            hit = True
            if previous and previous["units"].get(n) == ident:
                found = parts(lib / module)
                expected = {e: previous["outputs"][str(module.with_suffix(e))] for e in PARTS
                            if str(module.with_suffix(e)) in previous["outputs"]}
                if found != expected or ".olean" not in found:
                    raise ValueError(f"Invalid private library output for {n}")
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                found = None
                if resumed and resumed["units"].get(n) == ident:
                    found, lines = stage.restore(n, target, graph)
                    if lines:
                        with publish_lock:
                            drafts[n] = lines
                if not found:
                    found = restore(entry, target, ident)
                if not found:
                    found = compile_source(n, module, target, entry, ident, tasks)
                    hit = False
                if previous:
                    with publish_lock:
                        replace_unit(target, lib / module, Path(tmp) / "previous" / module,
                                     rollback, found, invalidate)
            with publish_lock:
                units[n] = ident
                signatures[n] = interfaces(n, found, imports, full_imports)
                outputs.update({str(module.with_suffix(e)): h for e, h in found.items()})
            if release and not hit and n in drafts:
                release()
            return hit

        def receive(reused, compiled):
            # Only the scheduler writes these private copies. No compiler
            # sees a module until Lean has parsed its final import header.
            incoming, closed = follow.poll(reused, compiled)
            changed = {}
            for n, text in incoming.items():
                f = files[n]
                if stamp(f) != meta[n]:
                    raise ValueError(f"Staged input changed before submission for {n}")
                f.write_text(text, encoding="utf-8", newline="\n")
                hashes[n], meta[n] = fingerprint(f), stamp(f)
                changed[n] = f
            if changed:
                deps, visibility = headers(project, flags, exe, env, files, changed)
                for n in changed:
                    if deps[n] != graph[n] or visibility[n] != private[n]:
                        raise ValueError(f"Imports changed before compiling {n}")
            return changed, closed

        problems = getattr(stage, "declaration_errors", None)
        hits, built = dispatch(graph, order, children, priority, jobs, compile_one, problems=problems,
                               pipeline=pipeline, delayed=follow.pending if follow else (),
                               receive=receive if follow else None)
        indexes = sum(1 for _ in tables.glob("*/ready/index"))
        if any(stamp(files[n]) != meta[n] for n in order):
            raise ValueError("Local inputs changed during compilation")
        inputs = {str(files[n].relative_to(project)): hashes[n] for n in order}
        record = dict(inputs=inputs, outputs=outputs, units=units, graph=flavor, external=snapshot,
                      roots=list(map(str, externals)), targets=targets, depth=max(priority.values()))
        if drafts is not None:
            record.update(graph=key("sketch", flavor), provisional=True,
                          imports={n: graph[n] for n in order}, holes=drafts)
            if problems:
                record.update(declaration_errors=problems,
                              deferred=[n for n in order if n not in units and n not in problems])
        marker = Path(tmp) / "inputs.json"
        marker.write_text(json.dumps(record), "utf-8")
        if previous:
            backup = Path(tmp) / "original.json"
            (lib / "inputs.json").replace(backup)
            rollback.callback(backup.replace, lib / "inputs.json")
        marker.replace(lib / "inputs.json")
        if config_hash(project) != config or not active(project, lib, provisional=drafts is not None):
            raise ValueError("Project or dependencies changed while compiling")
        if not previous and not streaming:
            if invalidate:
                invalidate(None, None)
            if dest.exists():
                backup = Path(tmp) / "previous"
                dest.rename(backup)
                rollback.callback(backup.rename, dest)
            lib.rename(dest)
        rollback.pop_all()
        if verified is not None:
            verified.update({files[n].relative_to(project): meta[n] for n in order})
    return dict(ok=not problems, scope="declarations" if drafts is not None else "private_modules",
                library=str(dest), modules=len(order),
                reused=len(hits), compiled=len(built), depth=max(priority.values()), packed=packed, indexes=indexes,
                scan_s=round(scan_s, 3), seconds=round(time.perf_counter() - started, 3))


def command(cache, targets, jobs, threads, *, official=False):
    from engine import addresses, call
    from contextlib import contextmanager

    @contextmanager
    def ownership():
        lock = addresses()[1]
        try:
            handle = lock.open("xb")
        except FileExistsError as exc:
            raise ValueError("Stop the project service or wait for the active build") from exc
        try:
            with handle:
                yield
        finally:
            lock.unlink(missing_ok=True)

    lock = addresses()[1]
    if lock.exists() and lock.stat().st_size == 32:
        result = call(dict(op="compile", cache=str(cache.resolve()), modules=targets,
                           jobs=jobs, threads=threads, official=official))
        if not result["ok"]:
            raise ValueError(result["output"])
        return result["build"]
    with ownership():
        return compile_project(cache, targets, jobs, threads, official=official)


def compile_project(cache, targets, jobs, threads, *, official=False, invalidate=None, verified=None):
    project = Path.cwd()
    cache = cache.resolve()
    lean, dirs = paths(project, cache)
    if dirs[1].exists():
        raise ValueError("Use an idle clean checkout for private module builds")
    if official:
        fast = library(project, dirs, compiled=True)
        dest = fast.parents[1] / "official" / fast.name
        # The executable digest is part of every module key. The upstream
        # compiler never accepts a local unit from the accelerated build.
        result = build(project, lean, dirs, targets, jobs=jobs, threads=threads, dest=dest,
                       log=lambda n: print(f"Compiled {n}", file=sys.stderr, flush=True))
        result["scope"] = "official_modules"
        if fast.is_dir() and active(project, fast):
            a = json.loads((fast / "inputs.json").read_text("utf-8"))
            b = json.loads((dest / "inputs.json").read_text("utf-8"))
            if a["inputs"].items() >= b["inputs"].items() and a["external"] == b["external"]:
                different = [k for k, v in b["outputs"].items() if a["outputs"].get(k) != v]
                result.update(compared=len(b["outputs"]), differing=different)
        return result
    exe = private_driver(lean, dirs, cache)
    return build(project, exe, dirs, targets, jobs=jobs, threads=threads, cache=cache,
                 invalidate=invalidate, verified=verified,
                 log=lambda n: print(f"Compiled {n}", file=sys.stderr, flush=True))


def private_driver(lean, dirs, cache):
    import tactics
    root = native.prefix(lean)
    if (tactics.location(cache) / "build.json").exists():
        os.environ["LEAN_PATH"] = os.pathsep.join(map(str, dirs))
        return tactics.installed(root, cache, dirs[1], driver=True)
    return native.compiler(root)
