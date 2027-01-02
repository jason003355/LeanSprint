#!/usr/bin/env python3
"""Lean 4 batch preflight, incremental rechecks, and separate Lake verification."""
from __future__ import annotations

import argparse
import json
from multiprocessing import AuthenticationError
from pathlib import Path
import secrets
import subprocess as sp
import sys
import time

from batch import Batch, header, name, report as evaluate
from engine import addresses, call


def report(out, failed, declarations, mapping):
    ok, detail = evaluate(out, failed, declarations, mapping)
    if detail.strip():
        print(detail.rstrip())
    return int(not ok)


class Worker:
    def __init__(self, cmd):
        self.cmd, self.proc, self.key = cmd, None, None
        self.previous = None
        self.marker = "leansprint-" + secrets.token_hex(12)

    def close(self):
        if self.proc:
            self.previous = None
            p, self.proc = self.proc, None
            try:
                p.stdin.close()
            except BrokenPipeError:
                pass
            try:
                p.wait(timeout=10)
            except sp.TimeoutExpired:
                p.kill()
                p.wait()
            p.stdout.close()

    def check(self, batch, source):
        key = batch.key()
        if not self.proc or self.key != key or self.proc.poll() is not None:
            self.close()
            self.key = key
            helper = Path(__file__).with_name("Warm.lean").resolve()
            self.proc = sp.Popen(self.cmd + ["--run", str(helper), self.marker],
                                 stdin=sp.PIPE, stdout=sp.PIPE, encoding="utf-8")
            print("Loading imports", flush=True)
        if self.previous and self.previous[0] == source:
            print("Unchanged input. Reusing the last preflight.", flush=True)
            return self.previous[1]
        p = self.proc
        p.stdin.write(json.dumps(source, ensure_ascii=False) + "\n")
        p.stdin.flush()
        for line in p.stdout:
            before, marker, rest = line.partition(self.marker)
            if before:
                print(before, end="", flush=True)
            if marker:
                failed, out = json.loads(rest)
                self.previous = (source, (out, failed))
                return out, failed
        raise ValueError("Worker stopped. Check the local Lean version and imports.")


def once(cmd, source, *, env=None):
    r = sp.run(cmd + ["--stdin", "-DwarningAsError=true"], input=source,
               stdout=sp.PIPE, stderr=sp.STDOUT, encoding="utf-8", env=env)
    return r.stdout, r.returncode != 0


def build(lake, modules):
    if addresses()[1].exists():
        if call({"op": "stats"}).get("lake_args", []) != lake[1:]:
            raise ValueError("Use the same Lake arguments as the running project service")
        result = call({"op": "build", "modules": modules})
        if result["output"]:
            print(result["output"].rstrip())
        return int(not result["ok"])
    targets = ["+" + name(m) for m in dict.fromkeys(modules)]
    return sp.run([*lake, "--wfail", "build", *targets]).returncode


def show_impact(costs):
    if costs["mathlib_entries"]:
        print(f"Full Mathlib reaches {costs['mathlib_consumers']}/{costs['local_modules']} "
              "local modules via", ", ".join(costs["mathlib_entries"]))


def main():
    if sys.argv[1:2] == ["codex-https"]:
        import codex_https
        return codex_https.main(sys.argv[2:])
    if sys.argv[1:2] == ["context"]:
        import source_context
        return source_context.main(sys.argv[2:])
    if sys.argv[1:2] == ["history"]:
        import coach
        return coach.main(sys.argv[2:])
    if sys.argv[1:2] == ["compose"]:
        import compose
        return compose.main(sys.argv[2:])
    if sys.argv[1:2] == ["paper"]:
        import paper
        return paper.main(sys.argv[2:])
    if sys.argv[1:2] == ["work"]:
        import work
        return work.main(sys.argv[2:])
    if sys.argv[1:2] == ["finish"]:
        import prebuild
        return prebuild.main(sys.argv[2:], finish=True)
    if sys.argv[1:2] == ["migrate"]:
        import migrate
        return migrate.main(sys.argv[2:])
    if sys.argv[1:2] == ["recover"]:
        import recover
        return recover.main(sys.argv[2:])
    if sys.argv[1:2] == ["prebuild"]:
        import prebuild
        return prebuild.main(sys.argv[2:])
    if sys.argv[1:2] == ["trial"]:
        import trial
        return trial.main(sys.argv[2:])
    if sys.argv[1:2] == ["revise"]:
        import revise
        return revise.main(sys.argv[2:])
    if sys.argv[1:2] == ["brief"]:
        import brief
        return brief.main(sys.argv[2:])
    if sys.argv[1:2] == ["port"]:
        import port
        return port.main(sys.argv[2:])
    if sys.argv[1:2] == ["sweep"]:
        import sweep
        return sweep.main(sys.argv[2:])
    if sys.argv[1:2] in (["mcp"], ["doctor"]):
        import gateway
        return gateway.main(sys.argv[2:], diagnose=sys.argv[1] == "doctor")
    if sys.argv[1:2] == ["outline"]:
        import outline
        return outline.main(sys.argv[2:])
    if sys.argv[1:2] == ["draft"]:
        import draft
        return draft.main(sys.argv[2:])
    if sys.argv[1:2] == ["lean"]:
        from lean_fast import compile_file
        return compile_file(sys.argv[2:])
    service = ("start", "serve", "stats", "stop", "prime", "prepare", "connect", "batch", "find",
               "probe", "focus", "repair", "solve", "iterate", "combine", "build", "compile", "tactics",
               "pack", "compile-imports")
    if len(sys.argv) > 1 and sys.argv[1] in service:
        import engine
        return engine.main()
    p = argparse.ArgumentParser(description=__doc__, epilog=(
        "Windows self-test: doctor. MCP stdio: mcp. Private Lean CLI: lean [--cache DIR | --direct] ARGS. Index paper: paper SOURCE --out INDEX. "
        "Windows: codex-https EXE ARGS. Proof excerpts: context MODULE... [--from OLD]. Paper steps: outline SOURCE. Claim map: draft FILE. Generate modules: compose --plan FILE --out DIR. "
        "Review many drafts: sweep TREE --out NEW_FOLDER. "
        "Migrate: migrate ROOT --from OLD --cache DIR --out NEW_FOLDER. "
        "Solve a draft checkout: port ROOT --cache DIR --out NEW_FOLDER. Open goals: brief RESULTS. "
        "Test selected edits on a live port: trial RESULTS --edits CHANGES --out NEW_FOLDER. "
        "Share pending modules: work RESULTS --worker NAME. "
        "Verify checked proposals: finish ROOT --cache CACHE --report RESULTS --out NEW_FOLDER. "
        "Compile finished branches: prebuild ROOT --report RESULTS --cache CACHE. "
        "Isolate proof errors in a separate copy: recover ROOT --cache CACHE --out NEW_FOLDER. "
        "Project service commands: " + ", ".join(service) +
        ". Run start --help for setup. An active service handles check, loop and build."))
    p.add_argument("mode", choices=["plan", "check", "loop", "verify"])
    p.add_argument("modules", nargs="+", type=name, metavar="Module.Name")
    p.add_argument("--src", type=Path, default=Path("."), help="local Lean source root")
    p.add_argument("--lib", type=Path, default=Path(".lake/build/lib/lean"))
    p.add_argument("--use-built", action="store_true", help="ignore timestamps of unselected modules with a compiled .olean")
    p.add_argument("--direct", action="store_true", help="preflight with lean already configured on PATH")
    p.add_argument("--lake-arg", action="append", default=[], help="one Lake argument, use = for flags")
    p.add_argument("--axiom", action="append", type=name, default=[], metavar="Full.Name")
    p.add_argument("--stdin", action="store_true", help="check an in-memory edit with the running service")
    p.add_argument("--suggest", action="store_true",
                   help="look up unknown or deprecated names, or report full Mathlib imports after success")
    p.add_argument("--inputs", nargs="+", action="extend", type=name, metavar="DECL",
                   help="inspect premise paths, quantified conditions and structure fields")
    p.add_argument("--json", action="store_true", help="return a plan or service check as JSON")
    p.add_argument("--trim", action="store_true",
                   help="plan only: preflight focused Mathlib imports for the full source closure")
    args = p.parse_args()
    lake = ["lake", *args.lake_arg]
    cmd = ["lean"] if args.direct else [*lake, "env", "lean"]
    if (args.stdin or args.suggest or args.inputs) and args.mode != "check":
        p.error("--stdin, --suggest and --inputs require check")
    if args.json and args.mode not in ("check", "plan"):
        p.error("--json requires check or plan")
    if args.trim:
        if args.mode != "plan" or args.use_built or args.axiom:
            p.error("Use plan --trim on saved sources without --use-built or --axiom")
        if not addresses()[1].exists():
            p.error("Run lean_batch.py start before using plan --trim")
        from trim import proposal
        batch = Batch(args.src, args.lib, args.modules, all_sources=True)
        _, summary = proposal(batch)
        print(json.dumps(summary, ensure_ascii=False))
        return 0
    if args.mode in ("check", "loop") and addresses()[1].exists():
        if (args.src != Path(".") or args.lib != Path(".lake/build/lib/lean") or
                args.use_built or args.direct or args.lake_arg):
            p.error("Use the running service's configuration or stop it before a standalone check")
        msg = dict(op="check", modules=args.modules, axioms=args.axiom)
        if args.suggest:
            msg["suggest"] = True
        if args.inputs:
            msg["inputs"] = args.inputs
        if args.stdin:
            msg["text"] = sys.stdin.buffer.read().decode("utf-8-sig").replace("\r\n", "\n")
        while True:
            r = call(msg)
            if args.json:
                print(json.dumps(r, ensure_ascii=False))
            else:
                if r["output"]:
                    print(r["output"].rstrip())
                if r.get("lookup_error"):
                    print("Name lookup failed:", r["lookup_error"])
                if "import_impact" in r:
                    show_impact(r["import_impact"])
                if "inputs" in r:
                    print("Inputs by declaration count. Inspect premise paths and proof fields.")
                    for group in r["inputs"]:
                        print(f"{group['count']}  {group['name']} ({group['kind']})")
                        for use in group["uses"]:
                            suffix = " (implicit)" if use["implicit"] else ""
                            print(f"  {use['declaration']}  {use['path']}{suffix}  {use['role']}  {use['type']}")
                for row in r.get("suggestions", []):
                    for hit in row["matches"]:
                        status = " [deprecated]" if hit.get("deprecated") else ""
                        print(f"{row['query']} → {hit['name']}{status} ({hit['module']})\n  {hit['type']}")
                        if new := hit.get("replacement"):
                            print(f"  → {new['name']} ({new['module']})\n  {new['type']}")
                print("Preflight", "passed" if r["ok"] else "failed",
                      r["mode"], f"in {r['seconds']:.3f}s", flush=True)
            if args.mode != "loop":
                return int(not r["ok"])
            print("Enter to recheck, q to quit", flush=True)
            line = sys.stdin.readline()
            if not line or line.strip().lower() in ("q", "quit"):
                return int(not r["ok"])
    if args.mode == "check" and (args.stdin or args.json or args.suggest or args.inputs):
        p.error("Run lean_batch.py start before using --stdin, --json, --suggest or --inputs")
    if args.mode == "verify":
        code = build(lake, args.modules)
        if code or not args.axiom:
            return code
        source = "".join("import " + n + "\n" for n in args.modules)
        source += "".join("#print axioms " + d + "\n" for d in args.axiom)
        return report(*once([*lake, "env", "lean"], source), args.axiom, {})
    # Lake may generate a manifest on first use. Finish setup before taking
    # the first snapshot so the initial check does not discard its own result.
    if not args.direct and args.mode != "plan" and not Path("lake-manifest.json").exists():
        sp.run([*lake, "env", "lean", "--version"], check=True)
    worker = Worker(cmd)
    try:
        while True:
            start = time.perf_counter()
            batch = Batch(args.src, args.lib, args.modules, args.use_built)
            if args.mode == "plan" and args.json:
                print(json.dumps(dict(order=batch.order, imports=[f.render(d) for d, f in batch.frontier],
                                      **batch.impact()), ensure_ascii=False))
                return 0
            print("Preflight order:", " -> ".join(batch.order), flush=True)
            if args.mode == "plan":
                print("Imports:", " ".join(n for n, _ in batch.frontier) or "(implicit only)")
                costs = batch.impact()
                print("Longest local chain:", " -> ".join(costs["longest_chain"]))
                show_impact(costs)
                return 0
            source, mapping = batch.render(args.axiom)
            result = worker.check(batch, source) if args.mode == "loop" else once(cmd, source)
            try:
                status = report(*result, args.axiom, mapping)
            except ValueError as err:
                print(err, file=sys.stderr)
                status = 1
            if not batch.unchanged():
                print("Files changed during the check. Discard this result and recheck.")
                worker.close()
                status = 1
            print("Preflight", "failed" if status else "passed",
                  f"in {time.perf_counter()-start:.3f}s", flush=True)
            if args.mode != "loop":
                return status
            print("Enter to recheck, q to quit", flush=True)
            line = sys.stdin.readline()
            if not line or line.strip().lower() in ("q", "quit"):
                return status
    finally:
        worker.close()


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    try:
        sys.exit(main())
    except (OSError, ValueError, sp.CalledProcessError, EOFError, AuthenticationError, RuntimeError) as err:
        sys.exit(f"lean-batch: {err}")
    except KeyboardInterrupt:
        sys.exit(130)
