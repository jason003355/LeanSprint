# Checking and repair

## Measure the edit cycle

Time a representative failing edit through its first verified correction. Count agent requests, worker starts, full checks, failed attempts, and official builds. Compare the time from submitting a check to receiving diagnostics with the time until the next substantive edit. Count overlapping work once. A background command's lifetime can include useful agent work. Gaps can include model generation, review, queueing or idle time.

| What dominates | First change to test |
| --- | --- |
| Long gaps between edits | Fetch the goal, relevant types and first failure together. Use `brief --attempts` to inspect a failed transplant, then submit edits for several proofs together. |
| Many worker starts or tiny files | Use `stats` to confirm reuse. Keep one service running. Use `plan` to find shared imports and check a related group together when the combined scope is appropriate. |
| Repeated errors in one proof | Inspect the expected type and the first actual mismatch. Isolate an uncertain premise in a short lemma. Change the proof strategy if the same obstruction remains. |
| Long suffix checks | On a checked snapshot use `iterate` or `solve --local --plan`. A prefix `focus` also works for an unfinished file. |
| Waiting for the whole project | Read [Project workflow](projects.md). Keep a stable declaration graph, work from the live reports and resume after restarts. |
| Many overlapping builds | Share the project service, give each source one writer and send ready targets to one official build. |

For example, saving 50 ms on 2,000 serial checks saves at most 100 seconds. Removing 200 avoidable 30-second agent cycles saves up to 100 minutes. Measure the actual critical path before extrapolating.

## Choose the least expensive useful check

Use an active Lean editor for one goal. For repeated edits or several clients, use the [project service](engine.md). Run from the Lake project root. When imports have not been built yet, use the project's documented setup to prepare its dependencies first.

```sh
python "$SKILL/scripts/lean_batch.py" plan Paper.Base Paper.Main
python "$SKILL/scripts/lean_batch.py" start
python "$SKILL/scripts/lean_batch.py" loop Paper.Base Paper.Main --axiom Paper.result
```

The first check loads imports. Send a newline on the same stdin after editing. Read through the next prompt. Send `q` and a newline when finished. An agent without a persistent terminal can use its editor session or the single-pass `check` command. Correct errors shown in the original file and line. Revisit the original module if preflight line mapping is ambiguous.

Set `--src src`, `--lib PATH`, repeated `--lake-arg=VALUE` or `--direct` on `start` when needed. Mirror Lake arguments on `verify` and `audit.py`. Without a service, these options also apply to individual checks. `--direct` assumes a prepared `LEAN_PATH`. Standalone `--use-built` trusts existing compiled dependencies even when timestamps suggest staleness. Prefer the default behavior.

## Know what is reused

- The planner walks conventional one-line imports and combines selected or stale local sources in dependency order. It tracks the timestamps and sizes of local files and compiled dependencies it visits. It leaves package imports to Lean.
- One worker reuses command snapshots from an unchanged prefix. Keep speculative edits close to the end when natural. If earlier definitions change, rerun the affected suffix.
- Identical input can reuse the last preflight, including a failure. Header, tracked artifact and Lake configuration changes cause a restart. A change detected during a check discards the result.
- Restart after changes to external packages, environment variables, plugins, or files with preserved timestamps. Check the actual project whenever freshness is uncertain.
- Combining sources can expose an undeclared dependency, alter visibility or change a private name. Use Lake directly for complex import syntax, mixed systems, custom elaboration or unexpected batch behavior. The worker is version-sensitive. Do not upgrade an existing project to make preflight work.

## Diagnose the first meaningful error

| Symptom | Next action |
| --- | --- |
| Type mismatch or implicit argument failure | Inspect `#check @name` and the expected term. Compare binder order, universes and coercions. |
| A tactic cannot close the goal | Inspect the remaining goal. Isolate the algebraic or logical fact that is missing. |
| A proof search times out | Narrow the rewrite set or extract a local lemma, then time the same check again. |
| Declaration missing or duplicated | Check imports, namespace and whether a compiled module already contains the inlined declaration. |
| A compiled file disappears during a build | Check other Lake processes writing the same output tree. Coordinate completion before retrying affected targets. |
| The same mathematical obstacle persists | Revisit the induction invariant and test a small boundary case before trying more tactics. |
