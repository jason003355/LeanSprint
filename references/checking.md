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
- The projection closes conventional anonymous sections at file boundaries. Explicitly close sections and namespaces in finished sources. Combining sources can still expose an undeclared dependency, alter visibility or change a private name. Use Lake directly for complex import syntax, mixed systems, custom elaboration or unexpected batch behavior. The worker is version-sensitive. Do not upgrade an existing project to make preflight work.

Run `plan Root --json` to see the current preflight order, the longest chain of local imports and which files directly import `Mathlib`. The count `mathlib_consumers` includes those files and their local descendants, even when some are already compiled. The longest chain counts modules. Time the slow branches separately. Compile a shared dependency when its repeated elaboration warrants a different worker header. For small, changing files, check the downstream module directly.

## Find imported declarations

Use the project service. Set `LF` to the absolute path of `scripts/lean_batch.py`.

```sh
python "$LF" find MeasureTheory.withDensity_apply Matrix.rank_mul_le_left
python "$LF" find Nat.add_com --import Init --limit 3
python "$LF" check Paper.Main --suggest --json
```

Group up to 32 likely names in one `find` request. It defaults to `import Mathlib`. Repeat `--import` to reproduce a narrower header with compiled modules. Exact names get one signature and its defining module. For an unresolved projection such as `Filter.eventually_atTop.1` or `and_comm.mpr`, look for the parent statement with `exact: false`. Check the direction in the actual proof.

A deprecated alias can pass `#check` and still fail when used in a proof. Review its `replacement` signature when Lean provides one. The first unresolved name builds an index for this worker. It considers close spellings, omitted namespaces, word boundaries such as `finset_sum` and `finsetSum`, and shared terms. Lean resolves up to five candidates per query in the imported environment. A successful lookup may return an empty list.

`check --suggest` adds suggestions for up to six unknown or deprecated names in a failing check, using its current imports. The diagnostics and failure status remain in place. Check the type, direction, hypotheses and coercions of any proposed lemma before using it. Local binders, new draft declarations and opened namespaces require a check in the actual file. Use `#check @name` there to inspect implicit arguments.

On a successful check of a multi-file closure, `import_impact` identifies full Mathlib imports and counts the files that inherit them. Narrow broad imports in shared files early. For a finished legacy draft see [import trimming](projects.md).

## Review shared assumptions

Select the public results together. A single shared premise can leave several of them conditional.

```sh
python "$LF" check Paper.Main --inputs Paper.upper Paper.attains Paper.optimal --json
```

The service reads the checked declaration types, including implicit binders. Each use gives a path, type and role. `data` identifies ordinary project structures. `certificate` marks a structure with evidence, and `premise` marks a condition. Inspect paths such as `s.ready` inside a certificate. A result may need a construction of `s` from the original data.

An input `∀ j, Contact j` retains its quantifier. Conjunctions can give separate paths. Negations, disjunctions and implications stay whole. An occurrence solely in the conclusion does not count. The service follows project structure fields, including reducible structure aliases, and stops at repeated structure types.

Review frequent inputs against the paper. A common domain such as a market is expected. A certificate of optimality may still need a construction. For each extra input, find the proof that supplies it under the original hypotheses. Check the [independently written target type](formalization.md#capture-the-intended-statement) before treating a result as complete. The list describes the supplied inputs. Check opaque predicates, library structures and indirect dependencies separately. Even an empty list leaves the statement and definitions to review.

## Locate a slow elaboration step

A timeout can point at the theorem header while a single application deep in the proof consumes the budget. Before repeating the full check, use the declaration's first line and its last nonblank line.

```sh
python "$LF" focus Paper.Main --profile-from 84 --through 112
```

The worker temporarily profiles one command with a 5,000 heartbeat budget. Set `--budget N` to adjust the diagnostic limit. Start at the command itself, including any leading attributes. The reply has `scope=profile_prefix` and keeps the original line numbers. Look at `profile.steps` for unambiguous matches to source lines and `profile.applications` for function names. The profiler reports nested costs above half the budget. Their counts overlap. A step can have no unique source match, and a short budget can expire before the original problem.

For slow applications, inspect the implicit arguments with `#check @name`. Supply the function or predicate by name, such as `(p := fun x => …)`. When `Measurable.comp` is expensive, give the inner map a type, prove its measurability separately, then use `have hm := hg.comp hf`. If needed, use `change Measurable (g ∘ f)` to expose the composition. This separates inference of the maps from reduction of the concrete goal.

If Lean still unfolds a large definition, first prove the fact for an arbitrary function of the right type. Apply that helper to the concrete function. Check the original file with `check`, then use the required independent verification. The temporary profiling options stay in memory.

## Diagnose the first meaningful error

| Symptom | Next action |
| --- | --- |
| Type mismatch or implicit argument failure | Inspect `#check @name` and the expected term. Compare binder order, universes and coercions. Supply the ambiguous function, predicate or domain by name, e.g. `(g := fun x => ...)`, before expanding search. |
| A tactic cannot close the goal | Inspect the remaining goal. Isolate the algebraic or logical fact that is missing. |
| A proof search times out | Narrow the rewrite set or extract a local lemma, then time the same check again. |
| Repeated timeouts in `isDefEq` or `whnf` | Give intermediate expressions explicit types. Isolate the application with a typed `have` and specify the named arguments inferred from a large term. |
| An unused argument or tactic fails the check | Read Lean's suggested edit. Remove redundant `simp` entries, restrict the scope of section variables and use a single-goal sequence when there is only one goal. Keep the project's warning policy. |
| Declaration missing or duplicated | Check imports, namespace and whether a compiled module already contains the inlined declaration. |
| A compiled file disappears during a build | Check other Lake processes writing the same output tree. Coordinate completion before retrying affected targets. |
| The same mathematical obstacle persists | Revisit the induction invariant and test a small boundary case before trying more tactics. |
