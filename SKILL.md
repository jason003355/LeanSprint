---
name: leansprint
description: Help your AI agent write, compile, and check Lean 4 code faster. Use for paper formalization, porting proofs between versions, tactic failures, expensive Mathlib imports, incremental builds and theorem audits.
license: Apache-2.0
---

# LeanSprint

Preserve the intended statement, every hypothesis and the project toolchain. Keep private material local. Work on trusted code within the requested edit scope.

## Existing Lean files

1. If the prompt or open file already gives enough context, write the related proof bodies together now. Submit directly to a verifier that gives diagnostics and permits fixes. Stop after complete acceptance. Extra reads, searches, preflight and service startup are optional.
2. With many old proofs, first compare signatures and definitions. Try the migration tools below before reasoning from scratch. When context is missing, read the file once or request `sprint_context` with `modules`, optional `targets` and a project-local `donor`. Reopen only omitted passages needed for the proof.
3. For a specific obstacle use one warm session. Batch all uncertain library names in one `sprint_find`. Try alternative tactics together with `sprint_probe` at the failing line, tracking the theorem by name. Log the argument in `approach` and a suspected missing lemma in `need` with `track`. After two failed attempts, inspect the goal and change the argument or check a counterexample. Use `sprint_batch` for independent requests.
4. For many reusable bodies, try `sprint_solve` with the donor. Only enable `write=true` with edit permission. For a whole revision run `migrate Root --from OLD --cache CACHE --out ../verified` and inspect `migration.json`. Work first on the unresolved proof blocking the most downstream statements.

## Paper to Lean

Read the proof and [source steps](references/windows.md#paper-to-draft). Pin the [main type and definitions](references/formalization.md#capture-the-intended-statement) independently from the paper. Write the top-level argument early. Check each premise needed by its helpers against the original assumptions with `audit.py claims.json --requirements --definitions defs.json`. Prove missing conditions before relying on them. Count matched claims and list unresolved obligations. Allow different proof routes. Repeat `audit.py claims.json --definitions defs.json` against the exported modules.

## Verification and setup

Reserve time for a complete upstream check of saved files and allowed axioms. Distinguish draft feedback from final acceptance. Close a service you started after its last client finishes.

The [Windows guide](references/windows.md) covers MCP and CLI use. From the project root use `python -B -X utf8 "$SKILL/scripts/lean_batch.py"` with `SKILL` set to this directory. Use `context Module --from Prior` for excerpts. Start the engine once with `start` or `start --cache CACHE` only for repeated checks. MCP starts it on demand.

[Project workflow](references/routes.md) · [Proof plans](references/proofs.md) · [Review](references/review.md) · [Source](https://github.com/jason003355/LeanSprint) · [License](LICENSE) · [Attribution](NOTICE) · [Citation](CITATION.cff)
