#!/usr/bin/env python3
"""Check a trusted paper-to-Lean claim map with the project's own Lake setup."""
from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from multiprocessing import AuthenticationError
from pathlib import Path
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import time

from lean_batch import build, name, once, report


def line(value, field):
    if not isinstance(value, str) or not value.strip() or len(value.splitlines()) != 1:
        raise ValueError(f"Expected one nonempty line in {field}")
    return value.strip()


def load_claims(path):
    raw = json.loads(path.read_text(encoding="utf-8-sig"))
    if not isinstance(raw, dict) or set(raw) != {"paper", "claims"}:
        raise ValueError("Provide exactly paper and claims")
    paper = path.parent / line(raw["paper"], "paper")
    if not paper.is_file():
        raise ValueError(f"Source paper missing: {paper}")
    rows = raw["claims"]
    if not isinstance(rows, list) or not rows:
        raise ValueError("Provide at least one claim")
    by_id, declarations = {}, set()
    for row in rows:
        if not isinstance(row, dict) or set(row) != {"id", "module", "declaration", "type", "depends"}:
            raise ValueError("Each claim needs id, module, declaration, type and depends")
        key = row["id"] = line(row["id"], "id")
        for field in ("module", "declaration"):
            row[field] = name(line(row[field], field))
        row["type"] = line(row["type"], "type")
        if key in by_id or row["declaration"] in declarations:
            raise ValueError(f"Duplicate claim or declaration at {key}")
        if not isinstance(row["depends"], list):
            raise ValueError(f"{key} needs a list of prerequisite claim IDs")
        row["depends"] = [line(dep, "depends") for dep in row["depends"]]
        by_id[key] = row
        declarations.add(row["declaration"])

    done, stack, ordered = set(), [], []

    def visit(key):
        if key not in by_id:
            raise ValueError(f"Unknown prerequisite {key} for {stack[-1]}")
        if key in stack:
            raise ValueError("Claim cycle: " + " -> ".join(stack + [key]))
        if key in done:
            return
        stack.append(key)
        for dep in by_id[key]["depends"]:
            visit(dep)
        stack.pop()
        done.add(key)
        ordered.append(by_id[key])

    for key in by_id:
        visit(key)
    return ordered


def claim_tests(rows, definitions=None):
    """Use the same explicit expected types in the live draft and the official import."""
    lines, declared, mapping = ["set_option autoImplicit false"], [], {}
    for key, term in (definitions or {}).items():
        decl = name(key)
        declared.append(decl)
        lines.append(f'example : (@{decl}) = ({line(term, "definition")}) := rfl')
        mapping[len(lines)] = (decl, 1)
        lines.append(f"#print axioms {decl}")
    for row in rows:
        decl = name(row["declaration"])
        declared.append(decl)
        lines.append(f'example : {line(row["type"], "type")} := @{decl}')
        mapping[len(lines)] = (line(row["id"], "id"), 1)
        lines.append(f"#print axioms {decl}")
    if not declared:
        raise ValueError("Select at least one claim")
    return "\n".join(lines) + "\n", declared, mapping


def requirements(rows, definitions=None, *, send=None):
    """Check fixed interfaces, separately from planning hints and final export."""
    if send is None:
        from engine import call as send
    if definitions is None:
        definitions = {}
    if not isinstance(definitions, dict):
        raise ValueError("Expected a JSON object mapping definition names to independent Lean terms")
    definitions = {name(k): line(v, "definition") for k, v in definitions.items()}
    modules = list(dict.fromkeys(r["module"] for r in rows))
    if not modules:
        raise ValueError("Select at least one recorded claim")
    snapshot = None

    def ask(op, **payload):
        nonlocal snapshot
        result = send(dict(op=op, modules=modules, requirements=True, **payload))
        token = result.get("source_id")
        if not token or result.get("mode") == "stale":
            raise ValueError("Could not pin the project source. " + result.get("output", "")[:800])
        if snapshot is not None and snapshot != token:
            raise ValueError("The project changed during the inspection. Retry on one revision.")
        snapshot = token
        return result

    # One batch in the usual case. Split only failed groups to isolate the
    # offending statements. Unused edges in the paper's plan are advisory.
    states = {}
    def assess(items):
        claims = [v for key, v in items if key[0] == "claim"]
        defs = {key[1]: v for key, v in items if key[0] == "definition"}
        r = ask("claims", claims=claims, definitions=defs)
        if r["ok"] and r.get("scope") == "claim_preflight":
            for key, _ in items:
                states[key] = dict(matched=True)
        elif len(items) == 1:
            states[items[0][0]] = dict(matched=False, diagnostic=r.get("output", "")[:2400])
        else:
            n = len(items) // 2
            assess(items[:n])
            assess(items[n:])

    assess([(("definition", k), v) for k, v in definitions.items()] +
           [(("claim", row["id"]), row) for row in rows])
    expected = {row["declaration"]: row["id"] for row in rows}
    scan = ask("check", inputs=list(expected))
    groups, missing = [], []
    if scan["ok"] and "inputs" in scan:
        groups = scan["inputs"]
    else:
        # A missing declaration should not hide the remaining signatures.
        # Do not run one check per theorem when the module itself is broken.
        base = ask("check")
        if not base["ok"]:
            return dict(scope="requirements_preflight", ok=False, source_id=snapshot,
                        project_error=base.get("output", "")[:2400], matched=0, total=len(rows))
        for decl in expected:
            one = ask("check", inputs=[decl])
            if one["ok"] and "inputs" in one:
                groups.extend(one["inputs"])
            else:
                missing.append(decl)
    inputs = {k: [] for k in expected}
    for group in groups:
        for use in group["uses"]:
            inputs[use["declaration"]].append(dict(name=group["name"], kind=group["kind"], **use))
    downstream = {row["id"]: set() for row in rows}
    for row in reversed(rows):
        for dep in row["depends"]:
            downstream[dep].add(row["id"])
            downstream[dep].update(downstream[row["id"]])
    report_rows = []
    for row in rows:
        key, decl = row["id"], row["declaration"]
        state = states["claim", key]
        item = dict(id=key, declaration=decl, expected_type=row["type"], **state,
                    inputs=inputs[decl], input_scan=decl not in missing)
        if not state["matched"]:
            item["planned_users"] = sorted(downstream[key])
            item["unmatched_planned_users"] = sorted(k for k in downstream[key]
                                                    if not states["claim", k]["matched"])
        report_rows.append(item)
    checks = {k: states["definition", k] for k in definitions}
    count = sum(r["matched"] for r in report_rows)
    return dict(scope="requirements_preflight", source_id=snapshot,
                ok=not missing and count == len(rows) and all(v["matched"] for v in checks.values()),
                matched=count, total=len(rows), definitions=checks, claims=report_rows,
                note="Inputs describe existing binders. Review them against the source. "
                     "Plan edges do not establish proof dependencies. Audit the exported modules separately.")


def preflight(rows, definitions=None):
    from engine import call
    result = call(dict(op="claims", modules=list(dict.fromkeys(r["module"] for r in rows)),
                       claims=rows, **({"definitions": definitions} if definitions else {})))
    print(result["output"].rstrip())
    if not result["ok"] or result.get("scope") != "claim_preflight":
        return 1
    print(f"Draft preflight matched {len(rows)} recorded types. Audit the exported modules separately.")
    return 0


def audit(rows, lake, jobs=2, *, definitions=None):
    modules = list(dict.fromkeys(r["module"] for r in rows))
    result = build(lake, modules)
    if result:
        return result
    # Ask Lake for the official environment once. The child sees the exact rows
    # we built, even if the map is edited while the build is running.
    return sp.run([*lake, "env", sys.executable, "-B", str(Path(__file__).resolve()), "_imports"],
                  encoding="utf-8", input=json.dumps([rows, jobs, definitions])).returncode


def audit_cached(rows, cache, jobs, *, targets=None, replay=False, definitions=None):
    """Use a separately keyed official build, or replay the private build with upstream Lean."""
    import graph
    from from_cache import paths, active
    modules = list(dict.fromkeys(targets or [row["module"] for row in rows]))
    project = Path.cwd()
    result = graph.command(cache, modules, jobs, 4, official=not replay)
    print(json.dumps(result, ensure_ascii=False))
    exe, dirs = paths(project, cache.resolve())
    dirs[1] = Path(result["library"])
    env = dict(os.environ, LEAN_SYSROOT=str(dirs[0].parents[1]),
               LEAN_PATH=os.pathsep.join(map(str, dirs)))
    for var in ("LEANSPRINT_REGION_FILE", "LEANSPRINT_TABLES"):
        env.pop(var, None)
    marker = dirs[1] / "inputs.json"
    initial = marker.read_bytes()
    manifest = json.loads(initial)
    if manifest["targets"] != modules:
        raise ValueError("Audit targets changed during the build")
    if replay:
        counts = kernel_replay(exe, dirs, modules, manifest)
        status = int(not counts["ok"])
    elif targets:
        counts = project_axioms(exe, env, modules, manifest["units"])
        status = int(bool(counts["violations"]))
    else:
        modern = {m for m in modules if str(graph.module_path(m).with_suffix(".olean.private"))
                  in manifest["outputs"]}
        folder = dirs[1].parent / "audits" / dirs[1].name
        evidence = {}
        status = check_imports(rows, jobs, exe, env, modern, announce=False, definitions=definitions,
                               records=(folder, manifest["units"], evidence))
    if initial != marker.read_bytes() or not active(project, dirs[1]):
        raise ValueError("Inputs or compiled modules changed during the audit")
    if targets:
        print(json.dumps(counts, ensure_ascii=False))
    else:
        folder.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(dir=folder) as tmp:
            for key, data in evidence.items():
                pending = Path(tmp) / key
                pending.write_text(json.dumps(data), "utf-8")
                pending.replace(folder / key)
        if not status:
            count = len(modules) + int(bool(definitions))
            print(f"Reused {count-len(evidence)} official import checks.")
            passed(len(rows), len(modules))
    return status


def kernel_replay(exe, dirs, targets, manifest):
    """Replay local proof terms in upstream Lean. Only external dependencies are imported."""
    from batch import ALLOWED
    from graph import module_path
    import checker
    import regions
    if manifest.get("provisional") or manifest["targets"] != targets:
        raise ValueError("Kernel replay needs the complete, strictly compiled target graph")
    files = []
    for mod in manifest["units"]:
        rel = module_path(mod).with_suffix(".olean")
        if str(rel) not in manifest["outputs"]:
            raise ValueError(f"Missing replay input for {mod}")
        files.append((mod, str(dirs[1] / rel)))
    env = dict(os.environ, LEAN_SYSROOT=str(dirs[0].parents[1]),
               LEAN_NUM_THREADS="4", LEAN_PATH=os.pathsep.join(map(str, [dirs[0], *dirs[2:]])))
    for key in (regions.VARIABLE, regions.TABLES):
        env.pop(key, None)
    start = time.perf_counter()
    command = checker.command(exe)
    process = sp.run(command,
                     input=json.dumps([files, targets], ensure_ascii=False) + "\n", env=env,
                     stdout=sp.PIPE, encoding="utf-8", timeout=3600)
    if process.returncode:
        raise ValueError("Upstream kernel replay failed\n" + process.stdout[-2000:])
    data = json.loads(process.stdout)
    if data["modules"] != len(files) or not data["checked"] or data["checked"] < data["common"]:
        raise ValueError("Incomplete upstream kernel replay")
    extra = sorted(set(data["axioms"]) - ALLOWED)
    return dict(scope="upstream_kernel_replay", ok=not extra, violations=extra,
                helper="native" if len(command) == 1 else "lean_run",
                seconds=round(time.perf_counter()-start, 3), **data)


def project_axioms(exe, env, targets, units):
    """One upstream invocation for the entire build, including private proofs.

    Legacy imports load private declaration bodies. Check module coverage
    against the official build graph, independently of the source scanner.
    """
    from batch import ALLOWED
    imports = "".join(f"import {name(m)}\n" for m in targets)
    expected = {name(m) for m in units}
    source = "import Lean\n" + imports + """
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let wanted := Std.HashSet.ofList ("WANTED".splitOn " ")
  -- The global name index chooses one module. Two modules can supply
  -- different proofs of the same proposition under the same name.
  let mut repeated : NameSet := {}
  for md in env.header.moduleData, imp in env.header.modules, idx in [:env.header.modules.size] do
    if !(wanted.contains imp.module.toString) then continue
    for n in md.constNames do
      if (env.getModuleIdxFor? n).map (·.toNat) != some idx then
        repeated := repeated.insert n
  for md in env.header.moduleData, imp in env.header.modules do
    if !(wanted.contains imp.module.toString) then continue
    let mut rows := #[]
    for ci in md.constants do
      if !ci.isTheorem && !ci.isAxiom then continue
      unless env.contains ci.name do throwError "Missing declaration {ci.name}"
      let deps ← if ci.isAxiom || repeated.contains ci.name then do
        let mut found : NameSet := {}
        if ci.isAxiom then found := found.insert ci.name
        for n in ci.getUsedConstantsAsSet do
          for ax in ← collectAxioms n do found := found.insert ax
        pure found.toArray
      else collectAxioms ci.name
      rows := rows.push (ci.name.toString, deps.map (·.toString))
    IO.println ("FLOW " ++ (toJson (imp.module.toString, rows)).compress)
""".replace("WANTED", " ".join(sorted(expected)))
    output, failed = once([exe, "-j4"], source, env=env)
    if failed:
        raise ValueError("Upstream axiom check failed\n" + output[-2000:])
    seen, axioms, bad = set(), set(), {}
    count = 0
    for line in output.splitlines():
        if not line.startswith("FLOW "):
            continue
        module, pairs = json.loads(line[5:])
        if module not in expected or module in seen:
            raise ValueError(f"Unexpected module in axiom report: {module}")
        seen.add(module)
        for declaration, deps in pairs:
            count += 1
            axioms.update(deps)
            if extra := set(deps) - ALLOWED:
                bad[declaration] = sorted(extra.union(bad.get(declaration, ())))
    if not expected or seen != expected:
        raise ValueError(f"Incomplete axiom check, missing {sorted(expected - seen)[:8]}")
    return dict(scope="official_project_axioms", modules=len(seen), declarations=count,
                axioms=sorted(axioms), violations=bad, ok=not bad)


def passed(rows, modules):
    print(f"PASS: {rows} recorded claims, {modules} modules. "
          "Review the map against the paper separately.")


def module_imports(groups, exe, env):
    """Resolve the actual artifacts in Lake's environment, including custom source roots."""
    header = "prelude\n" + "".join(f"import {name(m)}\n" for m in groups)
    output, failed = once([exe, "--deps"], header, env=env)
    paths = [Path(p) for p in output.splitlines()]
    if failed or len(paths) != len(groups) or any(
            p.suffix != ".olean" or not p.is_file() for p in paths):
        raise ValueError("Could not resolve Lean imports\n" + output[-1200:])
    return {m for m, p in zip(groups, paths, strict=True) if p.with_suffix(".olean.private").is_file()}


def check_imports(rows, jobs, exe="lean", env=None, modern=None, *, announce=True, records=None, definitions=None):
    # Importing multiple modules in one environment can hide a missing export.
    groups = {}
    for row in rows:
        groups.setdefault(row["module"], []).append(row)
    if modern is None:
        modern = module_imports(groups, exe, env)

    units_to_check = list(groups)
    if definitions:
        # A module may export a definition without exposing its body. Inspect
        # the compiled implementation in a normal import environment. The
        # public visibility of every theorem is still checked in isolation.
        units_to_check.append(None)

    def check(module):
        if module is None:
            head = "".join(f"import {name(m)}\n" for m in groups)
            body, declared, locations = claim_tests([], definitions)
        else:
            head = f"module\npublic import {module}\n" if module in modern else f"import {module}\n"
            body, declared, locations = claim_tests(groups[module])
        mapping = {head.count("\n") + i: pos for i, pos in locations.items()}
        text = head + body
        receipt = None
        if records is not None:
            from graph import key
            folder, units, _ = records
            # Includes upstream executable, options, dependency signatures and
            # exact module source. Always re-evaluate the current axiom policy.
            token = (key("imports-1", units[module], text) if module is not None else
                     key("definitions-1", [(m, units[m]) for m in groups], text))
            path = folder / (token + ".json")
            if path.exists():
                data = json.loads(path.read_text("utf-8"))
                if key(token, data["output"]) != data["digest"]:
                    raise ValueError(f"Damaged import record for {module}")
                return (data["output"], False, declared, mapping), None
        out, failed = once([exe, "-j4"], text, env=env)
        if records is not None and not failed:
            receipt = path.name, dict(output=out, digest=key(token, out))
        return (out, failed, declared, mapping), receipt

    failed = False
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for module, (result, receipt) in zip(units_to_check, pool.map(check, units_to_check)):
            if report(*result):
                which = module or "the recorded definitions"
                print(f"Failed while importing {which}. Review the recorded types and definitions.", file=sys.stderr)
                failed = True
            elif receipt:
                records[2][receipt[0]] = receipt[1]
    if failed:
        return 1
    if announce:
        passed(len(rows), len(groups))
    return 0


def main():
    if sys.argv[1:] == ["_imports"]:
        rows, jobs, definitions = json.load(sys.stdin.buffer)
        return check_imports(rows, jobs, definitions=definitions)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("map", type=Path, nargs="?", help="trusted JSON file with expected Lean types")
    checks = parser.add_mutually_exclusive_group()
    checks.add_argument("--all", dest="targets", nargs="+", type=name,
                        help="Audit every theorem and axiom in the official target closure")
    checks.add_argument("--replay", nargs="+", type=name,
                        help="Check safe declarations from a private build in the upstream kernel")
    checks.add_argument("--plan", action="store_true", help="validate the claim graph only")
    checks.add_argument("--requirements", action="store_true",
                        help="Compare the recorded types and list premise paths on the current draft")
    parser.add_argument("--definitions", type=Path, help="JSON mapping core names to expected Lean terms")
    checks.add_argument("--preflight", nargs="*", metavar="ID",
                        help="Check all or selected expected types in the running draft service")
    parser.add_argument("--lake-arg", action="append", default=[])
    parser.add_argument("--cache", type=Path, help="Run official Lean in a clean TOML project with matching pins")
    parser.add_argument("--jobs", type=int, default=2, help="Concurrent official import checks")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("Require positive --jobs")
    definitions = None
    if args.definitions:
        if args.targets or args.replay or args.plan or not args.map:
            parser.error("Use --definitions with a claim map and a type or export check")
        definitions = json.loads(args.definitions.read_text(encoding="utf-8-sig"))
        if not isinstance(definitions, dict) or not definitions:
            parser.error("Provide a nonempty JSON mapping of names to independent definition terms")
        definitions = {name(k): line(v, "definition") for k, v in definitions.items()}
    if args.targets or args.replay:
        if args.map or not args.cache or args.lake_arg or args.plan:
            parser.error("Use --all or --replay with --cache and no claim map")
        return audit_cached([], args.cache, args.jobs, targets=args.targets or args.replay,
                            replay=bool(args.replay))
    if not args.map:
        parser.error("Provide a claim map or --all MODULE ... --cache PATH")
    rows = load_claims(args.map)
    if args.requirements:
        if args.cache or args.lake_arg:
            parser.error("Requirements use the running project service")
        result = requirements(rows, definitions)
        print(json.dumps(result, ensure_ascii=False))
        return 0 if result["ok"] else 1
    if args.preflight is not None:
        if args.cache or args.lake_arg:
            parser.error("Preflight uses the running project service")
        if args.preflight:
            selected = set(args.preflight)
            rows = [r for r in rows if r["id"] in selected]
            if len(rows) != len(args.preflight):
                parser.error("Use distinct claim IDs from the map")
    for row in rows:
        deps = ", ".join(row["depends"]) or "none"
        print(f'{row["id"]} -> {row["module"]} / {row["declaration"]} (requires {deps})')
    if args.plan:
        print("Plan only. No proofs checked.")
        return 0
    if args.preflight is not None:
        return preflight(rows, definitions)
    if args.cache:
        if args.lake_arg:
            parser.error("Choose a Lake build or a matching dependency checkout")
        return audit_cached(rows, args.cache, args.jobs, definitions=definitions)
    return audit(rows, ["lake", *args.lake_arg], args.jobs, definitions=definitions)


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    try:
        sys.exit(main())
    except (OSError, ValueError, EOFError, AuthenticationError) as err:
        sys.exit(f"leansprint audit: {err}")
