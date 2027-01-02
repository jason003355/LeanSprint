#!/usr/bin/env python3
"""LeanSprint Engine. One private, local check service per trusted project."""
from __future__ import annotations

import argparse
import hashlib
import json
from contextlib import contextmanager
from multiprocessing.connection import Client, Listener
from multiprocessing import AuthenticationError
import os
import platform
from pathlib import Path
import secrets
import subprocess as sp
import sys
from tempfile import gettempdir
from tempfile import TemporaryFile
import threading
import time


def addresses():
    project = os.path.normcase(str(Path.cwd().resolve()))
    user = os.environ.get("USERPROFILE", str(Path.home()))
    tag = hashlib.sha256((user + "\0" + project).encode()).hexdigest()[:24]
    stem = "leansprint-" + tag
    root = Path(gettempdir())
    addr = (r"\\.\pipe" + "\\" + stem if os.name == "nt" else str(root / (stem + ".sock")))
    return addr, root / (stem + ".key")


@contextmanager
def wait_for_stop(conn, op):
    """Windows keeps a working directory locked until its process exits."""
    if os.name != "nt" or op != "stop":
        yield
        return
    import ctypes
    from ctypes import wintypes
    import _winapi
    # Pin the connected server while it is still processing this request.
    # Looking up a PID after the reply would race process exit and PID reuse.
    query = ctypes.WinDLL("kernel32", use_last_error=True).GetNamedPipeServerProcessId
    query.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.ULONG)]
    query.restype = wintypes.BOOL
    pid = wintypes.ULONG()
    if not query(conn.fileno(), ctypes.byref(pid)):
        raise ctypes.WinError(ctypes.get_last_error())
    handle = _winapi.OpenProcess(_winapi.SYNCHRONIZE, False, pid.value)
    try:
        yield
        if _winapi.WaitForSingleObject(handle, 30000) != _winapi.WAIT_OBJECT_0:
            raise TimeoutError("The service acknowledged stop but is still shutting down")
    finally:
        _winapi.CloseHandle(handle)


def call(data):
    addr, path = addresses()
    key = path.read_bytes()
    if len(key) != 32:
        raise OSError("Service starting")
    with Client(addr, authkey=key) as conn, wait_for_stop(conn, data.get("op")):
        conn.send_bytes(json.dumps(data, ensure_ascii=False).encode("utf-8"))
        return json.loads(conn.recv_bytes())


def revision():
    """Short source identity for cross-process compatibility, never a proof receipt."""
    h = hashlib.sha256()
    for path in sorted(Path(__file__).resolve().parent.iterdir()):
        if path.suffix in (".py", ".lean"):
            h.update(path.name.encode("utf-8") + b"\0" + path.read_bytes())
    return h.hexdigest()[:20]


@contextmanager
def startup_guard():
    """Let simultaneous Windows clients wait for the same service to become ready."""
    if os.name != "nt":
        yield
        return
    import ctypes
    from ctypes import wintypes
    api = ctypes.WinDLL("kernel32", use_last_error=True)
    create = api.CreateMutexW
    create.restype = wintypes.HANDLE
    create.argtypes = [wintypes.LPVOID, wintypes.BOOL, wintypes.LPCWSTR]
    wait = api.WaitForSingleObject
    wait.argtypes = [wintypes.HANDLE, wintypes.DWORD]
    wait.restype = wintypes.DWORD
    api.ReleaseMutex.argtypes = api.CloseHandle.argtypes = [wintypes.HANDLE]
    lock = create(None, False, "Local\\" + addresses()[1].stem)
    if not lock:
        raise ctypes.WinError(ctypes.get_last_error())
    try:
        if wait(lock, 180000) not in (0, 0x80):
            raise TimeoutError("Another project client is still starting the worker")
        try:
            yield
        finally:
            api.ReleaseMutex(lock)
    finally:
        api.CloseHandle(lock)


def serve(args):
    from broker import Pool
    identity = revision()
    addr, path = addresses()
    key = secrets.token_bytes(32)
    # Exclusive session ownership prevents two brokers writing a project's outputs.
    try:
        fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY | getattr(os, "O_BINARY", 0), 0o600)
    except FileExistsError:
        raise SystemExit("Session already started. Use stats to inspect it.")
    with os.fdopen(fd, "wb") as f:
        f.write(key)
    pool = None
    warming = {}
    active, exiting = set(), threading.Event()
    event_lock = threading.Lock()
    last = time.monotonic()

    def reply(conn, future):
        nonlocal last
        try:
            with conn:
                conn.send_bytes(json.dumps(future.result(), ensure_ascii=False).encode("utf-8"))
        except (OSError, EOFError):
            pass
        finally:
            with event_lock:
                active.discard(threading.current_thread())
                last = time.monotonic()

    def reaper():
        while not exiting.wait(min(20, args.idle)):
            with event_lock:
                expire = not active and time.monotonic() - last >= args.idle
            if expire:
                try:
                    call({"op": "_expire"})
                except (EOFError, OSError, AuthenticationError):
                    return

    try:
        pool = Pool(src=args.src, lib=args.lib, direct=args.direct, threads=args.threads,
                    workers=args.workers, slots=args.slots, parallel=args.parallel,
                    window_ms=args.window_ms, lakeargs=args.lake_arg, lean=args.lean,
                    portable=args.portable, cache=args.cache)
        with Listener(addr, backlog=48, authkey=key) as listener:
            if args.idle:
                threading.Thread(target=reaper, daemon=True).start()
            while True:
                try:
                    conn = listener.accept()
                except (AuthenticationError, EOFError, BrokenPipeError):
                    continue
                try:
                    if not conn.poll(15):
                        conn.close()
                        continue
                    msg = json.loads(conn.recv_bytes(64 * 1024 * 1024))
                    op = msg.get("op")
                    if op == "_expire" and (active or time.monotonic() - last < args.idle):
                        conn.send_bytes(b'{"ok":true}')
                        conn.close()
                        continue
                    last = time.monotonic()
                    if op in ("stop", "_expire"):
                        exiting.set()
                        pool.close()
                        for thread in list(active):
                            thread.join()
                        conn.send_bytes(json.dumps(dict(ok=True, stopped=True,
                                                        counters=pool.stats())).encode())
                        conn.close()
                        break
                    if op == "prime":
                        modules = list(dict.fromkeys(msg["modules"]))
                        if not modules or len(modules) > args.workers:
                            conn.send_bytes(json.dumps(dict(ok=False,
                                output=f"Prime between 1 and {args.workers} independent targets.")).encode())
                        else:
                            warming = {m: pool.submit(dict(op="check", modules=[m])) for m in modules}
                            conn.send_bytes(json.dumps(dict(ok=True, queued=modules)).encode())
                        conn.close()
                        continue
                    if op == "stats":
                        states = {m: ("pending" if not f.done() else f.result()["mode"])
                                  for m, f in warming.items()}
                        conn.send_bytes(json.dumps(dict(ok=True, pid=os.getpid(),
                            counters=pool.stats(), active=len(active), revision=identity,
                            src=args.src, lib=args.lib, idle=args.idle, lean=args.lean,
                            parallel=args.parallel, window_ms=args.window_ms,
                            requested_direct=args.direct,
                            last_prime=states,
                            project=str(Path.cwd()), workers=args.workers, slots=args.slots,
                            direct=pool.direct, runtime="portable" if pool.portable else "indexed",
                            worker=str(pool.binary), cache=str(args.cache) if args.cache else None,
                            lake_args=args.lake_arg,
                            native_tactics=bool(pool.tactic_cache), packed=pool.packed,
                            threads=args.threads)).encode("utf-8"))
                        conn.close()
                        continue
                    task = threading.Thread(target=reply, args=(conn, pool.submit(msg)), daemon=True)
                    with event_lock:
                        active.add(task)
                    task.start()
                except (OSError, EOFError, ValueError, AttributeError):
                    conn.close()
    finally:
        exiting.set()
        if pool and pool.dispatch.is_alive():
            pool.close()
        path.unlink(missing_ok=True)


def ensure_native(args):
    import native
    root = native.prefix(args.lean if args.direct else "lean")
    target = native.location()
    if not (target / "build.json").exists():
        target.parent.mkdir(parents=True, exist_ok=True)
        print("Building the pinned Windows worker locally...", file=sys.stderr, flush=True)
        native.compile_worker(root, target)


def start(args, args_list=None):
    args_list = sys.argv[2:] if args_list is None else args_list
    with startup_guard():
        return _start(args, args_list)


def _start(args, args_list):
    addr, path = addresses()
    if path.exists():
        try:
            current = call({"op": "stats"})
            if current.get("revision") != revision():
                raise ValueError("The service uses different LeanSprint sources. Check stats, then stop and restart.")
            requested = {"cache": str(args.cache) if args.cache else None,
                         "runtime": "portable" if args.portable else "indexed",
                         "src": args.src, "lib": args.lib, "requested_direct": args.direct,
                         "lean": args.lean, "lake_args": args.lake_arg}
            for flag in ("workers", "threads", "slots", "parallel", "idle", "window_ms"):
                if any(s.split("=")[0] == "--" + flag.replace("_", "-") for s in args_list):
                    requested[flag] = getattr(args, flag)
            differences = [k for k, v in requested.items() if current.get(k) != v]
            if differences:
                raise ValueError("Active service differs on " + ", ".join(differences) +
                                 ". Check stats before restarting.")
            return dict(current, started=False)
        except (FileNotFoundError, ConnectionRefusedError):
            if time.time() - path.stat().st_mtime < 10:
                raise OSError("Another process is starting this service. Retry stats.")
            # Only remove stale endpoint files for this project.
            path.unlink(missing_ok=True)
            if os.name != "nt":
                Path(addr).unlink(missing_ok=True)
    if not args.portable:
        ensure_native(args)
    flags = {"creationflags": sp.CREATE_NO_WINDOW} if os.name == "nt" else {"start_new_session": True}
    with TemporaryFile() as log:
        child = sp.Popen([sys.executable, "-B", str(Path(__file__).resolve()), "serve", *args_list],
                         stdin=sp.DEVNULL, stdout=sp.DEVNULL, stderr=log, **flags)
        until = time.monotonic() + 60
        while time.monotonic() < until:
            try:
                info = call({"op": "stats"})
                if info.get("revision") != revision():
                    raise ValueError("LeanSprint sources changed while launching the service")
                return dict(info, started=info["pid"] == child.pid)
            except (OSError, EOFError, AuthenticationError):
                if child.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read().decode("utf-8", errors="replace")[-2000:])
                time.sleep(0.08)
    raise RuntimeError("Worker startup failed. Run serve in a terminal for details.")


def add_launch(p):
    p.add_argument("--portable", action="store_true", help="Run the worker with lean --run",
                   default=os.name != "nt" or platform.machine().lower() not in ("amd64", "x86_64"))
    p.add_argument("--cache", type=Path, help="Trusted project with matching built dependencies")
    p.add_argument("--direct", action="store_true", help="Use a prepared LEAN_PATH")
    p.add_argument("--lean", default="lean", help="Lean executable for direct mode")
    p.add_argument("--lake-arg", action="append", default=[])
    p.add_argument("--src", default=".")
    p.add_argument("--lib", default=".lake/build/lib/lean")
    p.add_argument("--threads", type=int, default=4)
    p.add_argument("--slots", type=int, default=8)
    p.add_argument("--workers", type=int, default=2)
    p.add_argument("--parallel", type=int, default=3)
    p.add_argument("--window-ms", type=int, default=0)
    p.add_argument("--idle", type=int, default=1200, help="Idle seconds before shutdown (0 disables)")


def validate_launch(cli, args):
    if args.cache is not None:
        if args.direct or args.lean != "lean" or args.lib != ".lake/build/lib/lean":
            cli.error("--cache determines the compiled library and Lean search path")
        args.cache = args.cache.resolve()
    if min(args.slots, args.workers, args.threads, args.parallel) < 1 or min(args.idle, args.window_ms) < 0:
        cli.error("Counts must be positive and delays nonnegative.")


def acquire(options):
    cli = argparse.ArgumentParser()
    add_launch(cli)
    args = cli.parse_args(options)
    validate_launch(cli, args)
    return start(args, options)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    sub = cli.add_subparsers(dest="op", required=True)
    for op in ("start", "serve"):
        p = sub.add_parser(op)
        add_launch(p)
    p = sub.add_parser("find", help="Resolve names or find nearby imported declarations")
    p.add_argument("queries", nargs="+", help="1–32 plain Lean names or their projections")
    p.add_argument("--import", action="append", dest="imports",
                   help="compiled module, repeat to combine imports (default Mathlib)")
    p.add_argument("--limit", type=int, choices=range(1, 6), default=3)
    for op in ("check", "build", "probe", "focus", "repair", "solve", "iterate", "combine"):
        p = sub.add_parser(op)
        p.add_argument("modules", nargs="+")
        p.add_argument("--axiom", action="append", default=[], dest="axioms")
        p.add_argument("--json", action="store_true")
        if op == "probe":
            p.add_argument("--track", help="Record trials under this stable proof name in .lake")
            p.add_argument("--pivot", action="store_true", help="Try a different batch when blocked")
            p.add_argument("--approach", help="Argument attempted, with --track")
            p.add_argument("--need", help="Suspected missing premise or helper, with --track")
        if op in ("probe", "repair"):
            p.add_argument("--line", type=int, required=True)
            p.add_argument("--column", type=int)
            p.add_argument("--tactic", action="append", required=True, dest="tactics")
        if op in ("focus", "repair"):
            p.add_argument("--through", type=int, required=True, help="Last original line, inclusive")
        if op == "focus":
            p.add_argument("--profile-from", type=int, metavar="LINE",
                           help="Profile the declaration beginning on this original line")
            p.add_argument("--budget", type=int, help="Temporary heartbeat limit for --profile-from (default 5000)")
        if op == "iterate":
            p.add_argument("--replay", action="store_true",
                           help="Replay the entire suffix. --axiom alone replays requested dependencies.")
        if op == "combine":
            variants = p.add_mutually_exclusive_group(required=True)
            variants.add_argument("--candidate", action="append", type=Path,
                                  help="Complete candidate file. Repeat in order of preference")
            variants.add_argument("--stdin", action="store_true", help="JSON array of source texts")
            variants.add_argument("--from", dest="donor", type=Path,
                                  help="Try old proofs from a trusted Lean file or source tree")
            p.add_argument("--write", action="store_true", help="Save a fully checked merge")
        if op == "solve":
            p.add_argument("--from", dest="donor", type=Path,
                           help="Check proofs from a trusted older source first, then solve the rest")
            p.add_argument("--plan", type=Path,
                           help="JSON mapping original proof lines to bodies or --split outlines")
            p.add_argument("--tactic", action="append", default=[], dest="tactics",
                           help="Try this tactic before the built-in sequence")
            p.add_argument("--at", nargs=2, metavar=("LINE[:COLUMN]", "TACTIC"),
                           action="append", default=[], help="Prioritize a local hint")
            p.add_argument("--only", action="store_true", help="Omit the built-in tactics")
            p.add_argument("--split", action="store_true",
                           help="Try structured proof steps and report the resulting subgoals")
            p.add_argument("--local", action="store_true",
                           help="Try new bodies on a checked module or checkpoint. Read-only.")
            p.add_argument("--fix", action="store_true",
                           help="Also try closing one-line tactics at Lean error positions")
            p.add_argument("--budget", type=int, default=30000, help="Lean heartbeats per trial")
            p.add_argument("--limit", type=int, default=64, help="Maximum number of proof sites to search")
            p.add_argument("--write", action="store_true",
                           help="Apply verified edits to an unchanged saved project file")
        if op in ("check", "probe", "focus", "repair", "solve", "iterate"):
            p.add_argument("--stdin", action="store_true", help="Provide one candidate source on stdin")
    sub.add_parser("prime", help="Queue independent warm-ups and return immediately").add_argument(
        "modules", nargs="+")
    p = sub.add_parser("prepare", help="Persist a trusted import environment for future restarts")
    p.add_argument("modules", nargs="+")
    p.add_argument("--proofs", action="store_true",
                   help="Also check and checkpoint the saved proof commands for future edits")
    sub.add_parser("batch", help="Read an array of independent proof requests on stdin")
    for op in ("stats", "stop", "connect"):
        sub.add_parser(op)
    p = sub.add_parser("compile", help="Build a private module graph with the pinned Lean compiler")
    p.add_argument("modules", nargs="+")
    p.add_argument("--cache", required=True, type=Path, help="Trusted matching dependency checkout")
    p.add_argument("--official", action="store_true",
                   help="Use upstream Lean and compare matching private artifacts")
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--threads", type=int, default=4)
    for op in ("tactics", "compile-imports", "pack"):
        p = sub.add_parser(op)
        p.add_argument("cache", type=Path)
        if op == "compile-imports":
            p.add_argument("module")
    args = cli.parse_args()
    if args.op == "compile":
        if sys.version_info < (3, 11):
            cli.error("The module compiler uses Python 3.11+ for Lake TOML settings")
        import graph
        result = graph.command(args.cache, args.modules, args.jobs, args.threads, official=args.official)
        print(json.dumps(result, ensure_ascii=False))
        return 0
    if args.op in ("tactics", "compile-imports", "pack"):
        if addresses()[1].exists():
            raise ValueError("Stop the project service before preparing a new worker or library.")
        cache = args.cache.resolve()
        if args.op == "pack":
            import regions
            print(json.dumps(regions.prepare(cache)))
        elif args.op == "tactics":
            import tactics
            info = tactics.build(cache)
            print(json.dumps(dict(modules=info["tactics"]["modules"], sha256=info["sha256"],
                                  reused=info["reused"])))
        else:
            from from_cache import compile_imports, paths
            exe, dirs = paths(Path.cwd(), cache)
            compile_imports(Path.cwd(), exe, dirs, args.module)
        return 0
    if args.op == "connect":
        # A client can stay open across agent turns. It owns no proof state.
        for line in sys.stdin.buffer:
            try:
                msg = json.loads(line)
                if not isinstance(msg, dict) or msg.get("op") not in (
                        "check", "find", "focus", "probe", "repair", "solve", "iterate", "combine", "batch", "build", "stats"):
                    raise ValueError("Expected a proof, batch, build or stats request")
                response = call(msg)
            except (OSError, EOFError, ValueError, AuthenticationError) as e:
                response = {"ok": False, "mode": "client-error", "output": str(e)}
            print(json.dumps(response, ensure_ascii=False), flush=True)
        return 0
    if args.op in ("start", "serve"):
        validate_launch(cli, args)
    if args.op == "serve":
        serve(args)
        return 0
    if args.op == "start":
        result = start(args)
    else:
        msg = {"op": args.op}
        if args.op == "find":
            msg.update(queries=args.queries, imports=args.imports or ["Mathlib"], limit=args.limit)
        if args.op == "batch":
            msg["requests"] = json.load(sys.stdin.buffer)
        if args.op in ("prime", "prepare"):
            msg["modules"] = args.modules
        if args.op == "prepare":
            msg["proofs"] = args.proofs
        if args.op == "probe" and (args.track or args.pivot or args.approach is not None or args.need is not None):
            if not args.track:
                cli.error("--pivot, --approach and --need require --track TARGET")
            msg.update(track=args.track, pivot=args.pivot)
            for field in ("approach", "need"):
                if getattr(args, field) is not None:
                    msg[field] = getattr(args, field)
        if args.op in ("probe", "repair"):
            msg.update(line=args.line, tactics=args.tactics)
            if args.column is not None:
                msg["column"] = args.column
        if args.op in ("focus", "repair"):
            msg["through"] = args.through
        if args.op == "focus":
            if args.profile_from is not None:
                msg["profile_from"] = args.profile_from
            if args.budget is not None:
                msg["budget"] = args.budget
        if args.op == "iterate":
            msg["replay"] = args.replay
        if args.op == "combine":
            msg.update(modules=args.modules, axioms=args.axioms)
            if args.donor is not None:
                msg["donor"] = str(args.donor.resolve())
            else:
                msg["candidates"] = (json.load(sys.stdin.buffer) if args.stdin else
                                     [p.read_text("utf-8-sig") for p in args.candidate])
        if args.op == "solve":
            if args.local and (args.write or args.donor):
                cli.error("Local goal search is read-only and uses the existing checked module")
            msg["local"] = args.local
            if args.plan is not None:
                msg["plan"] = json.loads(args.plan.read_text("utf-8-sig"))
            if args.donor is not None:
                msg["donor"] = str(args.donor.resolve())
            if args.write and args.stdin:
                cli.error("--write takes a saved draft. Omit --stdin.")
            hints = []
            for pos, tactic in args.at:
                line, sep, column = pos.partition(":")
                if not line.isdecimal() or (sep and (not column.isdecimal() or int(column) < 1)):
                    cli.error("Use --at LINE[:COLUMN] TACTIC with one-based positions")
                hints.append(dict(line=int(line), column=int(column) if sep else 0, tactics=[tactic]))
            msg.update(tactics=args.tactics, hints=hints, budget=args.budget,
                       limit=args.limit, only=args.only, split=args.split, fix=args.fix)
        if args.op in ("check", "probe", "focus", "repair", "solve", "iterate", "build"):
            msg.update(modules=args.modules, axioms=args.axioms)
            if getattr(args, "stdin", False):
                raw = sys.stdin.buffer.read()
                msg["text"] = raw.decode("utf-8-sig").replace("\r\n", "\n")
        result = call(msg)
        if args.op in ("combine", "solve") and args.write:
            from solve import apply_checked
            result["written"] = result["ok"] and apply_checked(result)
    if args.op in ("check", "build") and not args.json:
        if result["output"]:
            print(result["output"].rstrip())
        verdict = "PASS" if result["ok"] else "FAIL"
        label = "preflight" if args.op == "check" else "official build"
        print(f"{label} {verdict}  {result['mode']}  {result['seconds']:.3f}s")
    else:
        print(json.dumps(result, ensure_ascii=False))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    try:
        sys.exit(main())
    except (OSError, ValueError, EOFError, AuthenticationError, RuntimeError, sp.CalledProcessError) as e:
        sys.exit(f"engine: {e}. Run start or serve in the same project root.")
    except KeyboardInterrupt:
        sys.exit(130)
