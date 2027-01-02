# Windows workflow

Use the project root in PowerShell. This build targets the official Windows x64 Lean 4.36.0 toolchain and Python 3.11+. Use only trusted Lean code, dependencies, prior versions, project configuration and local workers. A Lean command can execute code. The MCP server uses local standard input and output.

```powershell
$skill = Join-Path $HOME '.codex/skills/leansprint'
$lf = Join-Path $skill 'scripts/lean_batch.py'
$cache = 'C:/Research/PreparedDeps'
python -B -X utf8 $lf doctor --cache $cache --import Mathlib
```

Use the path to a built dependency checkout with matching pins. For a normal Lake checkout omit `--cache`. The self-test checks the worker and reruns the same small theorem. It reports first and repeated checks separately, plus the active service, native tactics and packed imports. A repeated hit does not estimate time to write a proof. The self-test closes a service it created. [Prepare the optional native components](compiler.md) once per toolchain and dependency set.

Concurrent starts in a single Windows session share a startup mutex. A client with incompatible scripts or explicit runtime settings reports the conflict. Check `stats` and coordinate with other writers before stopping a shared session. Keep project paths stable while a session is open.

## For slow Codex CLI connections

When fresh ChatGPT sessions repeatedly reconnect before any tool runs, compare this
optional launcher with your usual command. The next example starts a real model
session and consumes normal account usage. Use your trusted absolute path to the CLI.

```powershell
$exe = 'C:/path/to/codex.exe'
python -B -X utf8 $lf codex-https $exe --ephemeral 'Use $leansprint to check the current Lean project.'
```

It calls `codex exec` with the supplied arguments and per-process settings for the
OpenAI ChatGPT endpoint over HTTPS. Login is handled by your CLI. The launcher does
not edit configuration or reconnect an existing desktop conversation. Use it only for
new ChatGPT-backed CLI runs. Hosted API providers and custom endpoints may require
different settings. Keep the standard connection if it is already fast. Tested locally
with Windows CLI 0.177.1. Both the transport flags and endpoint can change in later versions.

[Codex CLI flags](https://developers.openai.com/codex/cli/reference/) ·
[Provider settings](https://developers.openai.com/codex/config-reference/) ·
[Upstream transport discussion](https://github.com/openai/codex/issues/58475)

## Read the working set once

When you have enough context and a verifier with actionable errors, write and submit the related proofs together. Use the next command only for missing context.

```powershell
python -B -X utf8 $lf context Paper.A Paper.B --from Prior
```

The MCP equivalent is `sprint_context` with `{"modules":["Paper.A","Paper.B"],"donor":"Prior"}`.
Use project-local relative paths. Omit the donor for a new development. Set `targets` or
`--targets Name1 Name2` for named proofs. Otherwise this command looks for whole
`sorry` or `admit` bodies in conventional, unindented theorems and lemmas.
It reads up to eight modules and the corresponding prior files without starting Lean.
`[L#]` starts a range of verbatim lines. Check omitted ranges when a needed definition
or goal is missing. The reader is lexical. A matching declaration header can still be
under different section variables, options or imports. Recheck every edited file.

On a short task with a required verifier that gives diagnostics, try the finished edit
there first. Use a warm probe when there is a specific unknown. Group independent
signature lookups into one request. On a large revision, use `migrate` to verify prior
bodies against the new environment before investigating the unresolved proofs.

## Paper to draft

```powershell
python -B -X utf8 $lf start --cache $cache
python -B -X utf8 $lf outline article.pdf --out steps.json --index index.json
```

For PDFs install PyMuPDF in the same Python environment. For TeX, use labeled environments. For Markdown, text or PDFs, use numbered headings followed by proofs. English and Chinese headings are supported. `outline` proposes boundaries, separates the written argument into steps and locates formulas and citations. Check each result against the source and inspect flagged PDF pages. Scans, multi-column PDFs, text with unusual numbering and proofs spanning several results need special attention. Supply the [explicit ranges](paper.md) via `--map ranges.json` if needed. A method tag or citation is a reading aid.

Write the intended Lean types in [claims.json](formalization.md#capture-the-intended-statement). Match IDs to source labels. Use the same imported modules in lookup and drafting. For example, in a fresh destination for the generated modules run

```powershell
python -B -X utf8 $lf outline article.pdf --claims claims.json --resolve --import Mathlib --out resolved.json
python -B -X utf8 $lf draft claims.json --import Mathlib --outline resolved.json --paper index.json
```

The resolver queries the project's Lean environment in groups of up to 32 names. Draft uses a bounded set of tactics and exact imported names, then asks Lean to check the proposals. Read the steps and supply a specific proof `--plan` for remaining gaps. The source digest, recorded types and import list must match. Use `--write` only to create new files after the full draft succeeds. Perform the [official checks](review.md) on saved files.

For a paper, record the expected terms for the key definitions independently in [defs.json](formalization.md#capture-the-intended-statement). The first command checks the running draft. The second checks the saved project with the upstream compiler.

```powershell
$audit = Join-Path $skill 'scripts/audit.py'
python -B -X utf8 $audit claims.json --requirements --definitions defs.json
python -B -X utf8 $audit claims.json --definitions defs.json --cache $cache
```

Review assumptions that appear as fields of a certificate or under quantifiers. Carefully check both counts and definition results. A signature can stay the same when a definition changes.

## Revision

Start in the revised source tree, with the new statements supplied. The previous version may be a Lean file or a separate tree. Use an output directory outside both versions and the dependency cache.

```powershell
python -B -X utf8 $lf migrate Paper.Main --from ../old --cache $cache --out ../checked --claims claims.json
```

The command inspects the target graph, builds a single donor index, tries prior bodies and repairs open sites. On an invalid proof it uses Lean's command ranges in a separate copy. A broken statement remains open. Explicit line plans may need remapping after isolation. Pass `--indexes ../old-index.json ../new-index.json` to include changed paper passages and dependents. Use `--checkpoint` for a resumable first pass on a stable draft. The [project guide](projects.md) covers progress reports and proof plans.

Read `migration.json` first. Header differences are a textual inventory of conventionally formatted theorems in the source trees. The build covers the selected roots and their imports. `proposals` records accepted donor sources at the lines of the draft used for proof search. `verified_imports` counts them only when the strict assembled project passes. With `--claims`, mapped types are checked against the exported declarations in the same upstream build. Without this option a successful build still needs a comparison against the paper. Only successful runs deliver `project/`. For unfinished work use `ready`, `blocked_by`, the declaration errors and the goal reports.

## Failed proofs

```powershell
python -B -X utf8 $lf probe Paper.Main --line 17 --track Paper.main --approach 'bound by induction' --need 'monotonicity of the step' --pivot --tactic 'rfl' --tactic 'omega'
python -B -X utf8 $lf history Paper.Main Paper.main
```

The first command tests alternatives at the same one-based point. The optional `--approach` and `--need` annotations require `--track`. Use them to record the attempted argument and any suspected missing premise. If Lean reports a counterexample, check it against the original assumptions. Treat a suspected premise as an open question. A repeated failure or two unsuccessful batches can trigger up to four other tactics. Inspect the exact goal, prior attempted tactics and returned advice. After further failures, test a small example and compare the statement to the source. Keep every hypothesis in the target fixed. The local database at `.lake/leansprint/progress.sqlite3` stores goals, tactics and diagnostics. Keep this file private. The current Lean snapshot controls reuse. Always check the assembled source after a promising trial.

## Use the engine from another skill

Keep the host skill's planning, LSP and library search. Register this stdio command in its MCP client. Use absolute paths and replace the examples with local values. Set the program to the Python executable and pass the arguments separately, in this order.

```json
{
  "command": "C:/Python313/python.exe",
  "args": [
    "-B", "-X", "utf8", "C:/Skills/leansprint/scripts/lean_batch.py",
    "mcp", "--project", "C:/Research/Project", "--cache", "C:/Research/PreparedDeps"
  ]
}
```

The eight tools are `sprint_context`, `sprint_check`, `sprint_probe`, `sprint_solve`, `sprint_find`, `sprint_batch`, `sprint_history` and `sprint_build`. No Python MCP package is needed on the server. The tools accept module names, with one-based lines and columns. Use `sprint_check` for unsaved complete text. Use `sprint_probe` to compare tactics and `sprint_batch` for independent requests. Use `sprint_solve` for open sites and a trusted project-local donor. For example

```json
{"module":"Paper.Main","line":17,"track":"Paper.main","approach":"bound by induction","need":"monotonicity of the step","tactics":["rfl","omega"]}
```

Successful MCP responses include the local tool duration in `timing.tool_s`. To see a
session countdown, add `--budget-seconds 600` to the server arguments. It starts at
the first tool call, including any warmup. It is advisory and will never interrupt a proof.
Follow the user's deadline and reserve time for the final verification.

Only `--allow-write` exposes `sprint_solve(write=true)`. The write requires full preflight and an unchanged local source file. Builds, caches and tracked history can create project artifacts. `sprint_build` runs a strict upstream Lake build in a configured checkout. Check its result as well as the axiom report. The server reuses or lazily starts the local service. For a dedicated client only, use `--private` to stop its own service at EOF. Shared clients should let the service expire when idle.
