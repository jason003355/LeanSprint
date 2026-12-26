"""Narrow a draft's single full Mathlib import before building the assembled project."""

from __future__ import annotations

import json
import re
import secrets
import time

from batch import header, name
from engine import call
from graph import module_path


def split(text, mod):
    modern, imports, start = header(text, mod)
    lines = text.splitlines(keepends=True)
    if (modern or imports != [("Mathlib", 0)] or
            not re.fullmatch(r"[ \t]*import[ \t]+Mathlib[ \t]*(?:\r?\n)?", lines[start-1])):
        raise ValueError(f"{mod}: trim expects a legacy proof file with one plain 'import Mathlib' line")
    return "".join(lines[:start-1]), "".join(lines[start:])


def inspect(mod, code, *, suggest):
    # ImportGraph ships with Mathlib. Its constant analysis omits tactic and
    # syntax dependencies. Check the candidate source again with its own imports.
    need = ("(ImportGraph.Shake.Lean.Environment.minimalRequiredModules env).map Name.toString"
            if suggest else "(#[] : Array String)")
    marker = "leansprint-imports-" + secrets.token_hex(12)
    probe = f"""
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let need := {need}
  let mut rows := #[]
  for (name, ci) in env.constants.map₂ do
    let value := if ci.isTheorem then "" else reprStr ci.value?
    rows := rows.push (name.toString, reprStr (ci.levelParams, ci.type), value)
  let data := (env.header.moduleNames.size, need, rows)
  logInfo ("{marker}" ++ (toJson data).compress)
"""
    reply = call(dict(op="check", modules=[mod], text=code+probe))
    output = reply.get("output", "")
    if not reply.get("ok") or output.count(marker) != 1:
        raise ValueError(f"{mod}: import check failed. Inspect the imports and syntax.\n{output[:900]}")
    size, (modules, rows) = json.loads(output.split(marker)[1].splitlines()[0])
    if not rows:
        raise ValueError(f"{mod}: no local declarations found")
    return size, modules, sorted(rows)


def narrow(work, targets, closure):
    """Operate only on the private assembly. Any failed comparison aborts publication."""
    if not targets or not set(targets).issubset(closure) or len(targets) != len(set(targets)):
        raise ValueError("Select distinct trim modules in the target closure")
    start = time.monotonic()
    proposed = {}
    report = {}
    for mod in targets:
        path = work / module_path(mod).with_suffix(".lean")
        text = path.read_bytes().decode("utf-8-sig")
        before, after = split(text, mod)
        old_size, modules, signatures = inspect(mod, text, suggest=True)
        if not modules or any(not name(m).startswith("Mathlib.") for m in modules):
            raise ValueError(f"{mod}: expected specific Mathlib imports, found {modules}")
        nl = "\r\n" if "\r\n" in text else "\n"
        proposal = before + "".join(f"import {m}{nl}" for m in modules) + after
        new_size, _, new_signatures = inspect(mod, proposal, suggest=False)
        if new_signatures != signatures or new_size >= old_size:
            raise ValueError(f"{mod}: changed declarations or no reduction in imported modules")
        proposed[path] = proposal
        report[mod] = dict(before=old_size, after=new_size, imports=modules, declarations=len(signatures))
    for path, proposal in proposed.items():
        path.write_bytes(proposal.encode("utf-8"))
    return dict(modules=report, seconds=round(time.monotonic()-start, 3))
