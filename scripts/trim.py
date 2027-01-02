"""Plan smaller Mathlib imports from the declarations in a legacy proof project."""

from __future__ import annotations

from itertools import pairwise
import json
import re
import secrets
import time

from batch import Batch, header, name
from engine import call


def split(text, mod):
    modern, imports, start = header(text, mod)
    lines = text.splitlines(keepends=True)
    if (modern or imports != [("Mathlib", 0)] or
            not re.fullmatch(r"[ \t]*import[ \t]+Mathlib[ \t]*(?:\r?\n)?", lines[start-1])):
        raise ValueError(f"{mod}: trim expects a legacy proof file with one plain 'import Mathlib' line")
    return "".join(lines[:start-1]), "".join(lines[start:])


# Run only on the original environment. The second probe must work without
# importing any of the analysis tools into the candidate.
ANALYZE = """
  -- Account for notation and tactics as well as constants in the final terms.
  let sc ← getScope
  let src := (← getFileMap).source
  let ctx := Parser.mkInputContext src "<stdin>"
  let opts : Parser.ParserModuleContext :=
    {env, options := sc.opts, currNamespace := sc.currNamespace, openDecls := sc.openDecls}
  let (_, parser, _) ← Parser.parseHeader ctx
  let mut ps := parser
  let stop := (← getRef).getPos?.getD src.rawEndPos
  let mut required := env.requiredModules
  while ps.pos < stop do
    let (cmd, ps', _) := Parser.parseCommand ctx opts ps {}
    if Parser.isTerminalCommand cmd || ps'.pos <= ps.pos || ps'.pos > stop then break
    ps := ps'
    let mut stack := #[cmd]
    while !stack.isEmpty do
      let stx := stack.back!
      stack := stack.pop ++ stx.getArgs
      if let some idx := env.getModuleIdxFor? stx.getKind then
        required := required.insert env.header.moduleNames[idx]!
  -- Preserve the order of competing instances in types and definition bodies.
  let mut providers : NameMap NameSet := {}
  for (_,ci) in env.constants.map₂ do
    let used := if ci.isTheorem then ci.type.getUsedConstantsAsSet else ci.getUsedConstantsAsSet
    for n in used do
      if Lean.Meta.isInstanceCore env n then
        if let some idx := env.getModuleIdxFor? n then
          let mod := env.header.moduleNames[idx]!
          if (`Mathlib).isPrefixOf mod then
            if let some c := env.find? n then
              let cls := c.type.getForallBody.getAppFn.constName?.getD .anonymous
              providers := providers.insert cls ((providers.getD cls {}).insert mod)
  let names := env.header.moduleNames
  let indices := fun (ms : NameSet) => ms.toArray.filterMap fun m =>
    (env.getModuleIdx? m).map fun i => (i : Nat)
  let deps := env.header.moduleData.map fun d =>
    d.imports.filterMap fun i => (env.getModuleIdx? i.module).map fun j => (j : Nat)
  let groups := (providers.toList.map fun (_,ms) => indices ms).filter (·.size > 1)
  let need := Json.mkObj [("names",toJson (names.map Name.toString)), ("deps",toJson deps),
    ("used",toJson (indices required)), ("instances",toJson groups)]
"""


def imports(need):
    """Minimize the root set, preserving order where the instances compete."""
    names, deps = need["names"], need["deps"]
    required = {i for i in need["used"] if names[i].startswith("Mathlib.")}
    # Keep Mathlib's base environment even for a proof using only core Lean.
    # The dependency pass removes it when any chosen import already includes it.
    required.update(i for i, n in enumerate(names) if n == "Mathlib.Init")
    if not required:
        raise ValueError("No specific Mathlib import found")

    # A legacy header loads imports depth first. A redundant early import
    # can determine which of two instances is registered last.
    def visit(roots):
        order = {}
        def add(i):
            if i not in order:
                for dep in deps[i]:
                    add(dep)
                order[i] = len(order)
        for i in sorted(roots):
            add(i)
        return order

    implied = visit(d for i in required for d in deps[i])
    roots = required - implied.keys()
    pairs = [p for group in need["instances"] for p in pairwise(sorted(group))]
    while pairs:
        rank = visit(roots)
        earlier = {a for a, b in pairs if a in rank and b in rank and rank[a] > rank[b]}
        if earlier <= roots:
            break
        roots.update(earlier)
    return [names[i] for i in sorted(roots)]


def inspect(mod, code, *, suggest):
    marker = "leansprint-imports-" + secrets.token_hex(12)
    analysis = ANALYZE if suggest else "  let need := Json.null"
    probe = f"""
open Lean Elab Command in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env ← getEnv
{analysis}
  let mut rows := #[]
  for (name, ci) in env.constants.map₂ do
    let value := if ci.isTheorem then "" else reprStr ci.value?
    rows := rows.push (name.toString, reprStr (ci.levelParams, ci.type), value)
  let data := (env.header.moduleNames.size, need, rows)
  logInfo ("{marker}" ++ (toJson data).compress)
"""
    reply = call(dict(op="inspect_imports", modules=[mod], text=code+probe))
    output = reply.get("output", "")
    if not reply.get("ok") or output.count(marker) != 1:
        raise ValueError(f"{mod}: import check failed. Inspect the imports and syntax.\n{output[:900]}")
    size, (need, rows) = json.loads(output.split(marker)[1].splitlines()[0])
    if not rows:
        raise ValueError(f"{mod}: no local declarations found")
    return size, imports(need) if suggest else [], sorted(rows)


def proposal(batch, targets=()):
    """Use the whole downstream proof, even when its imports have already been built."""
    start = time.monotonic()
    broad = [n for n, (_, deps, *_) in batch.files.items() if ("Mathlib", 0) in deps]
    if not broad or batch.modern:
        raise ValueError("Expected a legacy project with a plain 'import Mathlib' source")
    if targets and (len(targets) != len(set(targets)) or not set(targets) <= set(broad)):
        raise ValueError("Select distinct full Mathlib imports in the target closure")
    selected = targets or broad
    # Mixed consumers keep their other full Mathlib import. The official
    # build will still check them. Only project branches losing it here.
    if len(selected) != len(broad):
        affected, retained = set(selected), set(broad) - set(selected)
        for n in batch.order:
            local = {d for d, _ in batch.files[n][1]}
            if retained & local:
                retained.add(n)
            elif affected & local:
                affected.add(n)
        batch = Batch(batch.src, batch.lib, [n for n in batch.order if n in affected],
                      all_sources=True)
    parts = {}
    for mod in selected:
        path = batch.files[mod][3]
        raw = path.read_bytes()
        before, after = split(raw.decode("utf-8-sig"), mod)
        parts[path] = (raw.startswith(b"\xef\xbb\xbf"), before, after,
                       "\r\n" if b"\r\n" in raw else "\n")

    # A single shared import list covers uses in consumers that relied on
    # transitive Mathlib imports. Only selected entry files will be edited.
    code, _ = batch.render([])
    mod = selected[0]
    old_size, modules, signatures = inspect(mod, code, suggest=True)
    if not modules or any(not name(m).startswith("Mathlib.") for m in modules):
        raise ValueError(f"{mod}: expected specific Mathlib imports, found {modules}")
    def block(nl):
        return "".join(f"import {m}{nl}" for m in modules)
    proposed = {path: (before + block(nl) + after).encode("utf-8-sig" if bom else "utf-8")
                for path, (bom, before, after, nl) in parts.items()}
    overlay = {p: text.decode("utf-8-sig").replace("\r\n", "\n") for p, text in proposed.items()}
    trial = Batch(batch.src, batch.lib, batch.targets, overlay=overlay, all_sources=True)
    candidate, _ = trial.render([])
    new_size, _, checked = inspect(mod, candidate, suggest=False)
    if checked != signatures or new_size >= old_size:
        raise ValueError(f"{mod}: changed declarations or no reduction in imported modules")
    if not batch.unchanged() or not trial.unchanged():
        raise ValueError("Sources changed during import analysis")
    details = dict(before=old_size, after=new_size, imports=modules, declarations=len(signatures))
    report = dict(scope="import_preflight", checked=len(batch.order),
                  modules={n: details for n in selected}, seconds=round(time.monotonic()-start, 3))
    return proposed, report


def narrow(work, targets, closure, *, roots=None):
    """Operate only on the private assembly. Publication requires a separate build."""
    batch = Batch(work, work / ".lake/build/lib/lean", roots or sorted(closure), all_sources=True)
    if set(batch.order) != set(closure):
        raise ValueError("Local imports changed during assembly")
    proposed, report = proposal(batch, targets)
    for path, source in proposed.items():
        path.write_bytes(source)
    return report
