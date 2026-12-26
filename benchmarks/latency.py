"""Replay in-memory proof edits from a fixed parent. Run in a trusted project."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import platform
import subprocess as sp
import sys
import time


def require(value, detail):
    if not value:
        raise RuntimeError(str(detail)[:500])


def edit(text, number, replacement=None):
    lines = text.split("\n")
    line = lines[number - 1]
    cut = (line.rindex(" := by ") + len(" := by ") if " := by " in line
           else len(line) - len(line.lstrip()))
    require(line[cut:].strip(), "Select the start of a tactic")
    lines[number - 1] = line[:cut] + (replacement or "first | " + line[cut:])
    return "\n".join(lines)


def simple(args):
    from broker import Pool
    pool = Pool(direct=True)
    try:
        times = []
        raw = []
        base = "".join(f"def f{i} (x : Nat) : Nat := x + {i+1}\n" for i in range(100))
        for i in range(args.rounds + 1):
            text = base.replace("x + 100\n", f"x + {100+i}\n")
            start = time.perf_counter()
            r = pool.request(op="check", modules=["Triangle.Main"], text=text)
            ms = (time.perf_counter() - start) * 1000
            require(r["ok"], r)
            if i:
                require(r["mode"] == "incremental", r)
                times.append(round(ms, 3))
                raw.append(r["lean_ms"])
        return dict(window_ms=round(pool.window * 1000), request_ms=times, lean_ms=raw)
    finally:
        pool.close()


def repair_pair(args, pool, text):
    line = text.split("\n")[args.early - 1]
    start = (line.rindex(" := by ") + len(" := by ") if " := by " in line
             else len(line) - len(line.lstrip()))
    tactics = ["exact True.intro", "skip", "first | " + line[start:]]
    q = dict(modules=[args.module], axioms=[args.axiom])
    elapsed = {"serial": [], "repair": []}
    for i in range(args.rounds):
        order = ["serial", "repair"]
        if (i % 2 == 1) != args.repair_first:
            order.reverse()
        for mode in order:
            pool.clear()
            base = pool.request(op="check", **q)
            require(base["ok"] and base["restored"], base)
            t = time.perf_counter()
            if mode == "serial":
                for code in tactics:
                    check = pool.request(op="check", text=edit(text, args.early, code), **q)
                    require(check["ok"] == (code == tactics[-1]), check)
            else:
                check = pool.request(op="repair", line=args.early, column=start + 1,
                                     through=args.end, tactics=tactics, **q)
                require(check["ok"] and check["scope"] == "full_preflight" and
                        check["selected"] == tactics[-1] and
                        [a["ok"] for a in check["attempts"]] == [False, False, True], check)
            elapsed[mode].append(round((time.perf_counter() - t) * 1000, 1))
    return elapsed


def paper(args):
    from batch import Batch, report
    from broker import Pool, Worker
    from from_cache import environment
    from images import Image
    from native import file_digest
    source = Path(args.module.replace(".", "/") + ".lean")
    original = source.read_bytes()
    text = source.read_text(encoding="utf-8-sig")
    mods = [args.module]
    decls = [args.axiom]
    exe, lib, _ = environment(args.cache)
    pool = Pool(cache=args.cache)
    w = Worker(pool.cmd, 8, 3, lambda *args: None, pool.env)
    try:
        require(pool.tactic_cache, "Build native tactics first")
        batch = Batch(Path("."), lib, mods)
        require(batch.order == mods, "Prepare local imports first")
        body, mapping = batch.render(decls)
        image = Image(pool.binary, batch)
        require(image.exists(), "Prepare the import image first")
        if args.repair:
            elapsed = repair_pair(args, pool, text)
            require(original == source.read_bytes() and batch.unchanged(), "Inputs changed")
            return dict(sha256=hashlib.sha256(original).hexdigest(), repair_ms=elapsed)
        timings = dict(import_ms=[], startup_ms=[], early_full_ms=[], late_full_ms=[])
        if not args.before:
            timings.update(early_focus_ms=[])
        for _ in range(1 if args.ordinary else args.rounds):
            w.start(body, "load", image.directory)
            require(w.timing["restored"], w.timing)
            timings["import_ms"].append(w.timing["import_ms"])
            timings["startup_ms"].append(round(w.timing["startup_s"] * 1000, 3))

        def exchange(src, parent, target, declarations, locations, valid=True):
            start = time.perf_counter()
            row, = w.exchange([dict(slot=target, parent=parent, text=src)])
            elapsed = (time.perf_counter() - start) * 1000
            ok, out = report(row["output"], not row["ok"], declarations, locations)
            require(ok == valid and row["slot"] == target, out)
            if not valid:
                require(f":{args.early}:" in out, out)
            return round(elapsed, 3)

        base_ms = exchange(body, 8, 0, decls, mapping)
        if args.ordinary:
            # Add the same small theorem to each environment. Keep the
            # actual edits to existing proofs in a separate series.
            times = []
            for i in range(args.rounds):
                src = text + (f"\ntheorem leansprintTrans{i} (x y z : ℝ) (h : x ≤ y) "
                              "(k : y ≤ z) : x ≤ z := by\n  exact h.trans k\n")
                b = Batch(Path("."), lib, mods, overlay={source: src})
                command, loc = b.render(decls)
                times.append(exchange(command, 0, 1, decls, loc))
            require(original == source.read_bytes() and batch.unchanged(), "Inputs changed")
            return dict(sha256=hashlib.sha256(original).hexdigest(),
                        binary=file_digest(pool.binary), theorem_ms=times)
        early = edit(text, args.early)
        late = edit(text, args.late)
        wrong = edit(text, args.early, "exact True.intro")

        def render(new, local=False):
            b = Batch(Path("."), lib, mods, overlay={source: new})
            require(b.key() == batch.key(), "Different import environments")
            return b.render([], through=args.end) if local else b.render(decls)

        cases = {"early_full_ms": render(early), "late_full_ms": render(late)}
        if not args.before:
            cases["early_focus_ms"] = render(early, True)
        for i in range(args.rounds):
            for key in (reversed(cases) if i % 2 else cases):
                src, locations = cases[key]
                timings[key].append(exchange(src, 0, 1, [] if key == "early_focus_ms" else decls,
                                              locations))
        for partial in ([False] if args.before else [False, True]):
            bad, loc = render(wrong, partial)
            exchange(bad, 0, 1, [] if partial else decls, loc, False)
        w.close()

        # Separately exercise public requests, including the actual prefix-to-file transition.
        q = dict(modules=mods, axioms=decls)
        base = pool.request(op="check", **q)
        require(base["ok"] and base["restored"], base)
        if not args.before:
            partial = pool.request(op="focus", modules=mods, through=args.end, text=early)
            require(partial["ok"] and partial["scope"] == "prefix", partial)
            timings["focus_request_ms"] = round(partial["seconds"] * 1000, 3)
        full = pool.request(op="check", text=early, **q)
        require(full["ok"] and full["mode"] == "incremental", full)
        timings["full_request_ms"] = round(full["seconds"] * 1000, 3)
        bad = pool.request(op="check", text=wrong, **q)
        require(not bad["ok"] and f":{args.early}:" in bad["output"], bad)
        if not args.before:
            partial = pool.request(op="focus", modules=mods, through=args.end, text=wrong)
            require(not partial["ok"] and partial["scope"] == "prefix" and
                    f":{args.early}:" in partial["output"], partial)

        if args.oracle:
            for src, valid in ((text, True), (early, True), (late, True), (wrong, False)):
                proc = sp.run([exe, "-j4", "--stdin", "-DwarningAsError=true"],
                              input=src + f"\n#print axioms {args.axiom}\n", env=pool.env,
                              encoding="utf-8", stdout=sp.PIPE, stderr=sp.STDOUT, timeout=300)
                ok, out = report(proc.stdout, bool(proc.returncode), decls, {})
                require(ok == valid, out)
                if not valid:
                    require(f":{args.early}:" in out, out)
        require(original == source.read_bytes() and batch.unchanged(), "Inputs changed")
        return dict(sha256=hashlib.sha256(original).hexdigest(),
                    binary=file_digest(pool.binary), lines=[args.early, args.end, args.late],
                    window_ms=round(pool.window * 1000), oracle=args.oracle,
                    first_body_ms=base_ms, **timings)
    finally:
        w.close()
        pool.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", default=5, type=int)
    parser.add_argument("--before", type=Path, help="scripts folder from the baseline checkout")
    parser.add_argument("--simple", action="store_true", help="Run from the examples directory")
    parser.add_argument("--ordinary", action="store_true", help="Time appended real-order theorems")
    parser.add_argument("--repair", action="store_true", help="Compare three serial checks with repair")
    parser.add_argument("--repair-first", action="store_true", help="Start with the repair condition")
    parser.add_argument("--cache", type=Path)
    parser.add_argument("--module")
    parser.add_argument("--axiom")
    for option in ("early", "end", "late"):
        parser.add_argument("--" + option, type=int)
    parser.add_argument("--oracle", action="store_true", help="Also check raw inputs with stock Lean")
    args = parser.parse_args()
    if args.repair and (args.before or args.simple or args.ordinary or args.oracle):
        parser.error("Use --repair as a separate measurement with the current worker")
    if args.repair_first and not args.repair:
        parser.error("--repair-first requires --repair")
    if args.ordinary and (args.simple or args.oracle):
        parser.error("Use --ordinary as a separate measurement")
    if args.rounds < 1:
        parser.error("Use at least one round")
    sys.path.insert(0, str((args.before or Path(__file__).resolve().parents[1] / "scripts").resolve()))
    if args.simple:
        result = simple(args)
    else:
        if not (args.module and args.cache and args.axiom and args.early and args.end and args.late
                and 0 < args.early <= args.end < args.late):
            parser.error("Specify cache, module, axiom and ordered early, end and late line numbers")
        args.cache = args.cache.resolve()
        result = paper(args)
    print(json.dumps(dict(python=platform.python_version(), **result)))


if __name__ == "__main__":
    main()
