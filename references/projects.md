# Work across a draft project

Use `port` when a downstream proof needs statements that are still being proved. Use `sweep` when each draft should see only the saved project imports. Use [single-file proof plans](proofs.md) when there is just one module to change.

## Start from a stable draft

Work in a separate trusted checkout. Keep reviewed definitions and theorem statements in their real modules. For missing proofs write `by sorry` in this draft only. Keep each empty proof on its own line. Define `LF` as the absolute path to `scripts/lean_batch.py`. See [Compiler](compiler.md) for the supported Lake TOML layout and dependency cache. These examples use shell variables.

```sh
python "$LF" start --cache "$CACHE" --workers 3
python "$LF" port Paper.Main --cache "$CACHE" --from ../previous --split --checkpoint --out ../pass1
```

Omit `--from` when there is no earlier version. Specify all relevant roots on the same command. Choose a **new output directory** outside the Lean source trees for each pass. The service is optional for `port`. An isolated invocation can use `--portable` with upstream Lean. Keep repeated work on one project service to retain the declaration graph.

The scheduler checks dependencies first. Once Lean has closed a provisional module, the next module can read its declarations while the first process tries proof candidates in memory. Both jobs count toward `--jobs`. Reports appear in dependency order, even when a later search finishes first. Earlier proofs may still be missing. Only the assembled project can pass the final audit.

On `scope=incomplete_draft` read `declaration_errors` and `deferred`. Other branches continued checking. Fix the listed declaration or definition errors together, then run the same `port` command with `--resume ../pass1 --out ../pass2`. This reuses unaffected checkpoint units. On a live service the next scan can use the previous state directly. Missing imports, invalid headers or an import cycle need repair before scheduling. An incomplete graph never publishes a project, even with `remaining=0`.

## Recover a broken project

When a change breaks proofs across the project, let Lean locate them first. From a clean checkout with the failing sources, run the following command.

```sh
python "$LF" recover Paper.Main --cache "$CACHE" --out ../case
```

`recover` reads actual Lean command ranges. It isolates problems inside ordinary `theorem` and `lemma` proof terms. It rechecks the modified modules with placeholders in a temporary library so downstream errors can surface too. Diagnostics outside the supported ranges, including broken definitions and statement errors, stop the run. The original checkout stays intact. When `isolated` is zero there is no output directory. Use `port` directly for existing holes.

On success, inspect `../case/recovery.json`. Each entry links the original proof line to its new draft line. The file `../case/attempts/Paper/Main.plan.json` holds the exact failing terms for that module. Use an absolute path for `CACHE` and continue from the separate draft.

```sh
cd ../case/draft
python "$LF" start --cache "$CACHE" --workers 3
python "$LF" port Paper.Main --cache "$CACHE" --plans ../attempts --fix --checkpoint --out ../pass1
```

`--fix` includes outline search and tries to repair a failing terminal tactic. If goals remain, use the new draft lines with `brief` and `trial`. Include `--plans ../attempts` last when you integrate. Verify the complete result before transferring reviewed changes to the original project. For an upstream-only recovery, use `--portable` on `recover` and the project service.

## Start authoring before the scan ends

Run this from the same checkout once `stream.jsonl` appears.

```sh
python "$LF" brief ../pass1 --attempts --limit 8
python "$LF" brief ../pass1 --module Paper.Main --facts 8 --offset 8
```

A live report marks `partial=true` and counts only completed modules. Its order can change. Select a module by name while working on it. After the scan, the report ranks the earliest unfinished modules by the number of other unfinished modules they block. Use `waiting_on` to identify missing upstream proofs. A blocked module can still receive proof proposals.

Each goal has an original source line, column and indices into a shared `facts` table. Read `shared_context` together with each goal. Entries with a module and line are excerpts from earlier project statements. They are search hints. Confirm visibility, implicit arguments and exact types in Lean. Other entries come from Lean's pre-command environment.

Use `--attempts` to read the first rejected body and diagnostic. `body_line` is relative to that body. If Lean names a symbol, `references` may include a local declaration and up to two earlier examples. When an outline is partly filled, `open_steps` gives the remaining count and `subgoals` shows up to three such steps. Refer to the original **goal line** in edits, including the line with `sorry` in a multiline draft.

## Make the smallest mathematical correction

Write a plan as `../work/Paper/Main.plan.json` for `Paper.Main`. Each key is the original proof line. Give a complete proof term, a proof outline with holes, or an ordered list of alternatives. For example, `{"42":"by exact h"}`. The original draft stays fixed, even when a proposed proof spans many lines. Use `--split` to have Lean try outline leaves.

For long failed proofs, edit only the part that needs to change. Suppose `Paper.Bounds` uses a function whose first argument has changed. A file `edits.json` could contain the following requests.

```json
{
  "Paper.Bounds": {
    "42": {"bound x": "bound hx x"},
    "51": "by exact le_trans ha hb"
  },
  "Paper.Price.*": {
    "*": {"Old.price_le": "Market.price_le"}
  }
}
```

For repeated lines or a new subproof, edit the specific lines of `attempt.body`. The key `42` still identifies the goal in the draft. In this example, keep line 1 of the rejected proof, replace its lines 2 and 3, then delete its line 6.

```json
{"Paper.Bounds":{"42":[[2,2,"  have h := bound hx x\n  rw [h]"],[6,1,null]]}}
```

Each triple is `[first line, number of lines to remove, replacement]`. Count from 1 in the original rejected body, including `by`. Use a count of zero to insert before a line. To append, insert at one past the last line. Give the exact indentation. Keep edits in increasing order without overlap. Each edit applies to the same attempt, even if an earlier replacement changes its length. After a retry, use the new attempt and ticket. Wildcards are reserved for literal replacements.

During the scan, or later in the same service, check these changes immediately.

```sh
python "$LF" trial ../pass1 --edits edits.json --out ../round1
python "$LF" brief ../round1 --attempts
python "$LF" trial ../round1 --split --edits more.json --out ../round2
```

`trial` checks only the affected modules, up to 64 at a time. Lean reuses the first open workers while it keeps scanning other branches. By default, trial checks explicit terms and the earlier accepted plans for those modules. Add `--split` to search inside proof outlines and other open goals, or `--fix` to also try repairs at failing tactics. Independent clients can submit trials against the same immutable draft. Every client needs its own output directory. A result with `scope=provisional_trial` and `ok=true` covers the selected modules with provisional imports. It leaves the original report and sources intact. Updating the source graph or restarting the service requires a fresh `port` report.

For offline edits, `revise ../pass1 --edits edits.json --out ../work` writes unverified proposals. Both tools accept JSON on stdin. Supply a whole proof, a list of alternatives or literal replacements. Literal pairs in one rule apply simultaneously to all matching occurrences in the first rejected body. A rule with several pairs requires all anchors in the same proof. Wildcard module patterns require a wildcard line with literal replacements. Different matching rules create separate alternatives. An unmatched rule or stale draft produces an error. Review broad edits before running them.

## Keep a shared work queue

For a long session, add `--compact` to `work`. This lists fact names and any available source locations. On retries within the submitted modules, it also omits repeated source and paper excerpts. Goals, previous attempts, diagnostic references and paper labels are retained. Run `work ../pass1 --worker alice --source --paper ../paper.json` without `--compact` to read full signatures and excerpts for the current ticket. Reading the same ticket does not start a new Lean trial.

One writer can use this loop alone. When the user authorizes several writers, give each a distinct short name. Work in the same local checkout with the same live `port` output. One owner controls the service, moving sources and final builds. A writer needs two commands.

```sh
python "$LF" work ../pass1 --worker alice
python "$LF" work ../pass1 --submit TICKET --edits edits.json
```

The first call returns `assignment.module`, `assignment.ticket` and a packet of open goals, facts and failed attempts. Repeat it to recover an assignment. Add `--limit`, `--offset` or `--facts` to control the packet. Read the local definitions and the paper for this module. Work on the leading open proofs first.

For a submission replace `TICKET` with the current ticket and send a line-to-proof object such as `{"42":"by exact h","64":{"old x":"new hx x"}}`. Omit `--edits` to supply JSON on stdin. There is no outer module key for this command. Use `--split` or `--fix` for incomplete plans. The reply includes `last.complete`, `last.remaining` and the next ticket. It stays with the same module while errors remain, or takes the next available one. An accepted submission retires its ticket even if a proof failed. Repeating a stale submission is an error.

The queue prioritizes upstream modules. Writers can also work downstream using provisional statements. By default one writer owns a module at a time. `assignment=null` means no more unclaimed work in the current scan. Inspect `partial`, `open_modules` and `inspect` before concluding that the graph is done.

Add `--wait 120` to `--worker` and `--submit` while scanning. This waits up to 120 seconds for work without holding a queue lock. You can start a writer as soon as the owner launches `port`. An initial timeout before the first full report returns an error. Once reports exist, an empty reply with `partial=true` means the scan may still produce work. Use `--worker` to collect it. A submission is processed once, even if the client waits for the next task. After the scan closes the queue replies immediately.

### Share a large file

When a few large files dominate the remaining work, ask each authorized writer to use the same local queue and a distinct name.

```sh
python "$LF" work ../pass1 --worker alice --share-file --limit 8 --source
python "$LF" work ../pass1 --worker bob --share-file --limit 8 --source
python "$LF" work ../pass1 --submit TICKET --edits edits.json --limit 8 --source
```

Each ticket reserves up to `--limit` distinct original proof lines in `assignment.module`. Submit an object keyed only by `assignment.lines`, such as `{"42":"by exact h"}`. Writers draft in parallel. Checks of the same file take turns so that each includes previously accepted edits. Other files stay available. A writer keeps unfinished lines and receives a fresh ticket after every submission. Re-read the assignment by worker name if another check closed a goal. The latest accepted plan persists after a release. Choose `--share-file` for one large file or `--group` for several small ones.

### Group short modules

```sh
python "$LF" work ../pass1 --worker alice --group 4 --limit 24 --facts 4 --source --paper ../paper.json
python "$LF" work ../pass1 --submit TICKET --edits edits.json --limit 24 --facts 4 --source --paper ../paper.json
```

The ticket records the group size. For groups, read `assignment.modules` and keep an outer module key even when one remains. Submit changes for any subset of the assigned modules. For example, `{"Paper.Left":{"12":"by rfl"},"Paper.Right":{"24":{"old_step":"new_step"}}}`. Completed modules leave the assignment. Keep the new ticket for every remaining module. Repeat the packet options on each call. `--source` returns source ranges starting at the indicated line. Use [the paper index](paper.md) for the original argument. Reduce the group size for long proofs.

```sh
python "$LF" work ../pass1 --status
python "$LF" work ../pass1 --release TICKET
python "$LF" work ../pass1 --export ../work
```

Use `--release` for a handoff. Submitted results stay in `../pass1/work.sqlite`, local to this scan. After service shutdown the owner can still export the latest submitted results, including checked parts of incomplete modules. Use a fresh export directory each time. Keep `--report ../pass1` or `--plans ../pass1` for modules that received no submissions. Use `--plans ../work --plans ../pass1` on a fresh `port` after a restart. The queue never starts agents or edits the draft.

## Start upstream compilation while authoring

When writers share one `work` queue, start this command in a separate terminal as soon as the first open proof appears in the live `port` scan. Writers can accept and submit assignments while `port` continues scanning. Use spare CPU and memory for the upstream compiler. If `port` finds all the proofs itself, use its own verification result.

```sh
python "$LF" finish Paper.Main --cache "$CACHE" --follow ../pass1 --out ../checked --jobs 2
```

`--follow` reads complete records from `stream.jsonl` and accepted submissions from the local database. One upstream build stays open while writers work. A pending source waits outside the compiler pool. As each submission arrives, LeanSprint checks the source digest, assembles the proof in a private copy and asks Lean to read the finished import header. A module can run as soon as its final text and imports are ready. Compilation leaves the queue unlocked.

`finish` waits for the scan to close, verifies the full build and audits axiom dependencies before publishing the approved project. Check `audit.compiled` and `audit.reused` for totals across the entire build. `prebuilt` counts work already completed when the scheduler observed the final proof. It is included in those totals. No separate export or second finish is needed.

Keep the original project and scan fixed. After 1,800 idle seconds the command exits with the open modules and leaves the verified cache entries available. Change `--idle` to allow longer pauses. Restart the same command with a fresh destination after more submissions. Use the ordinary report workflow for mixed scans, edited declarations, import trimming and kernel replay.

For several reports or a single checkpoint during a draft, take a snapshot of the ready branches.

```sh
python "$LF" prebuild Paper.Main --cache "$CACHE" --report ../round2 --report ../round1 --report ../pass1 --jobs 1
```

`prebuild` reads completed results, reconstructs the exact checked text from the plans and verifies its digest. The first completed report for a module wins. With no report it uses saved sources. A conservative scan defers files with placeholders and all their consumers. Upstream Lean builds the remaining closure with warnings as errors, outside the provisional library. The result `official_ready` counts compiled, reused and deferred modules. It supplies cache entries for the eventual upstream build. It provides no axiom verdict. Let the command finish before final integration to avoid duplicate work.

## Integrate the results

If every module has a complete report, go directly to the strict upstream build. Include the shared export or individual trial reports in preference order, followed by the original scan. The resulting directory contains the checked source closure. This path also works after the service stops.

```sh
python "$LF" finish Paper.Main --cache "$CACHE" --report ../work --report ../pass1 --out ../checked
```

`finish` checks the original and proposed source digests, assembles the complete project and runs an independent strict compilation and axiom audit. Unfinished dependencies and failed checks prevent publication. The output directory itself is the project root. It skips another round of speculative proof search. Use `finish --replay` with a separate output directory for a private build with upstream kernel replay. The scope and limitations of each audit are in [Compiler](compiler.md).

### Reduce full Mathlib imports

Start with `plan Paper.Main --json`. A full Mathlib import in a shared file affects every downstream module in a clean build. For a legacy project whose entry files each have a single plain `import Mathlib` line, use the running project service to try a narrower header.

```sh
python "$LF" plan Paper.Main --trim
python "$LF" finish Paper.Main --cache "$CACHE" --out ../checked --trim
```

The preview is optional and reads saved sources. The second command works on a private copy and repeats the analysis after applying any `--report` proposals. Use bare `--trim` for all full imports, or `--trim Paper.Bounds Paper.Choices` to select entry files. Keep the final destination new. Avoid `--follow` with this operation.

The analysis uses [ImportGraph](https://github.com/leanprover-community/import-graph) and Lean's syntax to include dependencies used by downstream proofs. Selected entry files share one candidate list. A mixed consumer still importing all of Mathlib through another branch is left to the final build. Review the `before` and `after` counts as sizes of the combined imported environment. The `import_preflight` check compares local names, universe parameters, types and non-theorem values in the combined sources. A change or a failed check stops the export. An independent build and axiom audit must pass before `finish` publishes the copy. Check actual downstream clients, since narrower imports change which library declarations they inherit.

If modules still need to combine partial proposals, integrate accepted terms from each branch. Include earlier output directories for modules omitted from later trials.

```sh
python "$LF" port Paper.Main --cache "$CACHE" --from ../previous --split --plans ../round2 --plans ../round1 --plans ../pass1 --out ../pass2
```

Repeat `--plans` in preference order, keeping the previous accepted plans after the new proposals. Up to 16 different plans may target one line. Each selected proof must check in the current environment. Preserve `--from`, `--split`, `--fix` and `--budget` across passes to reuse searches. An explicit proof still runs under the original command options.

## Coordinate workers

- Assign each agent an independent module or set of goals when delegation is authorized. Share one draft and give each writer its own plan directory. One owner runs the integration command with all `--plans` folders. Concurrent edits to the same source cause avoidable rechecks.
- Use `trial` for any announced draft. Other service operations queue behind `port`. If another branch needs its own imports, run `port Paper.Branch --isolated --jobs 1 --cache "$CACHE" --out ../branch`. Include `--plans ../branch` on the next main pass. Budget memory for the extra process. Each live scan can retain up to `--jobs` additional interactive workers.
- Submit an announced draft while its Lean process is still available. The scan can hand that process directly to a writer. A later handoff may replace an idle worker after its proof trial passes. Busy workers, unfinished trials and workers requested in the current batch keep their slots during handoff. A trial still works if Lean has to reload its imports.
- On a live service, source edits trigger a dependency scan. Unchanged modules with matching imported interfaces can keep their work. A changed type or visible dependency invalidates consumers. The results include `searched` and `reused_drafts`.

## Resume after a restart

```sh
python "$LF" port Paper.Main --cache "$CACHE" --from ../previous --split --resume ../pass1 --plans ../work --plans ../pass1 --out ../pass3
```

`--checkpoint` saves a private declaration library and provisional results in the pass directory. Use `--resume` only with a trusted local output from the same checkout, compiler, worker, scripts, configuration and dependencies. A checkpoint can take hundreds of megabytes. Supply the reviewed plans separately. A resume reads the module keys and verifies the artifacts it copies. Reusing a proof answer also requires the same source, search settings and submitted or accepted plan. On a live unchanged service, omit `--resume`. Keep the newest useful checkpoint private.

## Read the result

`port` returns a nonzero exit code while work remains. Read `port.json`, `summary.json` and the per-module `.goals.json`. Check `errors` and `skipped` before interpreting any count. A proof position can be one step in a theorem. Review the latest failure in `rejected` or `outlines`. Partial streams are useful for authoring even if the scan later fails.

When every module passes, the owner automatically assembles the complete source closure, requests an upstream Lean build with its own cache and checks theorem and axiom dependencies. Only an approved `scope=official_project_axioms` result with `ok=true` publishes `OUT/project`. It includes the selected modules, toolchain and Lake configuration. Preserve other files and verify the final saved project against the paper with [Delivery review](review.md). A fully finished source tree can go straight to `audit.py`.

For an intermediate check, `port ... --replay` strictly compiles the integrated sources and sends their declarations to the upstream kernel. On success it produces `OUT/replayed` with `scope=upstream_kernel_replay`. Inspect `audit.skipped`. Use ordinary `port` for the upstream source build. See the [runnable revision example](../examples/revision/README.md).

## Independent drafts

With a service running in the saved project, put trial files at their module paths under `../drafts`.

```sh
python "$LF" sweep ../drafts --split --out ../attempt
python "$LF" brief ../attempt --tree ../drafts --attempts
python "$LF" revise ../attempt --tree ../drafts --edits edits.json --out ../changes
python "$LF" sweep ../drafts --split --plans ../changes --plans ../attempt --out ../checked
```

`sweep` checks each draft against the saved imports. A result of `individual_drafts` covers individual checks only. Compile and audit the assembled sources before delivery.
