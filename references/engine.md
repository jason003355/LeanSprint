# LeanSprint Engine

The engine ships with the LeanSprint skill. Use it from the root of a trusted Lean 4.36.0 Lake project. A project service accepts requests from local clients, keeps one process per active import environment, and retains a bounded set of recent states. All commands below use the same project directory.

## Start and inspect

```sh
python "$SKILL/scripts/lean_batch.py" start
python "$SKILL/scripts/lean_batch.py" stats
python "$SKILL/scripts/lean_batch.py" prime Paper.Main Paper.Other
```

Check the returned project, runtime and settings. The default pool has two workers, four Lean threads per worker, eight states per worker and up to three concurrent variants. One worker suffices for several edits sharing the same imports. Use `--workers` for distinct import environments and reduce it on machines with limited memory. Each process can hold several GiB of imported data. `prime` queues checks while the agent reads proofs. Request the current result with `check`.

On Windows x64, `start` builds an indexed executable once under `~/.leansprint/workers`. The builder checks the official compiler revision, the interpreter archive member and its exports. It links a private copy of that member with an exact symbol registry. The installed Lean toolchain remains intact. Use official Lake for dynamic plugins or complex initializers.

The portable service runs `lean --run` on the same Lean source. It supports concurrent clients, incremental checks and goal trials. It is the default outside Windows x64. Specify `start --portable` to select it on Windows. The native build, native tactics and disk images require the pinned Windows toolchain. Keep the project's Lean version fixed.

## Check and try alternatives

Use [`find` and `check --suggest`](checking.md#find-imported-declarations) for library names. A lookup shares the import worker without consuming a proof slot. The name index lives only in that worker and is discarded on eviction. Exact queries skip indexing. A `find` request over `connect` takes `queries`, an optional list of `imports` and an optional `limit`. Pass `"suggest": true` on a `check` request to see suggestions alongside an unknown name error.

Use `repair` when you have several replacements for a single tactic line and want a whole-file result in one request.

```sh
python "$SKILL/scripts/lean_batch.py" repair Paper.Main --line 42 --column 3 --through 45 --tactic "simp" --tactic "linarith" --axiom Paper.main
```

The worker replaces the text from the chosen character through the end of the line, including any comments there. Omit the column to start at the first non-space character. Give the last line of the proof as `--through`. It checks distinct candidates in groups of up to `--parallel` against the same captured source. Each prefix must pass with the remaining tactics in place. The first passing candidate in input order gets one whole-file check with any requested axiom reports. A later error is returned for diagnosis. No file is written.

Inspect `attempts` for the prefix results. If they all fail, the reply has `scope="prefix"` and `ok=false`. When the full check runs, use the outer `ok` and `scope="full_preflight"`. The `selected` tactic can still fail the full check. Apply the returned `replacement` line only to the same input after a successful check. Validate the saved source and use the official build for delivery.

```sh
python "$SKILL/scripts/lean_batch.py" check Paper.Main --axiom Paper.main --json
python "$SKILL/scripts/lean_batch.py" focus Paper.Main --through 45
python "$SKILL/scripts/lean_batch.py" probe Paper.Main --axiom Paper.main --line 42 --column 3 --tactic "simp" --tactic "exact h"
```

For repeated edits to an early proof, set `--through` to its last nonblank line in the original file. Lean reads the necessary dependencies and checks the prefix through that line. Later commands, closing scopes and file-wide checks may still fail. A prefix can also end before an intended declaration. For a named lemma, include `--axiom` with its fully qualified name to require it in the prefix. Always run a whole `check` after choosing the edit. Use the official build for delivery.

The position must point to the first character of an existing tactic in the original file. Lines and Unicode character columns start at 1. Omit the column for the first non-space character. Each batch accepts 1–16 alternatives. Use one tactic or a tactic combinator per alternative. Keep tactics free of external side effects. An exact position can be available even when the file has proof errors.

The engine obtains the first goal and its local context from Lean's information tree. It restores the saved Lean state after each alternative. Lean manages inference cache validity. Trials leave the source and retained check unchanged.

| Field | Meaning |
| --- | --- |
| `ok` in a check | Whole preflight succeeded, including requested axiom reports |
| `ok` in a focus | The prefix checked through the requested line. The reply includes `scope: "prefix"` and `through` |
| `ok` in a [profile](checking.md#locate-a-slow-elaboration-step) | The prefix checked under a temporary budget. The reply includes `scope: "profile_prefix"` and `profile`. Run the full check under the project's options. |
| `ok` in a probe | The request ran and returned trial results |
| `base_ok`, `base_mode` | Verdict and reuse mode for the unchanged source |
| `goal`, `other_goals` | First goal before the tactic and count of other goals there |
| `trials` | In input order, `solved` for a closed first goal, `open` for remaining goals or `error` for a failed or incomplete attempt |
| `trial_runs` | Number of fresh tactic executions. Repeated pure trials reuse the last batch at the same position in the exact snapshot. Their `millis` is the original trial time |

When the position is ambiguous or an edit changes several goals, test the full replacement. After a successful trial, apply the chosen edit and check the whole module. Run the final build and claim review on the saved files.

## Multiple clients

Keep one process per client open using `python -u "$SKILL/scripts/lean_batch.py" connect`. Write a UTF-8 JSON object on one line, then read one line before sending the next request. Separate clients can submit requests simultaneously.

```json
{"op":"check","modules":["Paper.Main"],"axioms":["Paper.main"]}
{"op":"repair","modules":["Paper.Main"],"line":42,"column":3,"through":45,"tactics":["simp","linarith"],"axioms":["Paper.main"]}
{"op":"focus","modules":["Paper.Main"],"through":45}
{"op":"focus","modules":["Paper.Main"],"profile_from":38,"through":45,"budget":5000}
{"op":"probe","modules":["Paper.Main"],"axioms":["Paper.main"],"line":42,"column":3,"tactics":["simp","exact h"]}
```

Add `text` with the complete edited source for one module to try a version in memory. Use the same text and axiom names for both requests to reuse a snapshot. The CLI accepts `--stdin` for the same purpose. The service coalesces identical requests, chooses the closest retained prefix for different edits and lets Lean decide which commands can be reused. For a stale result read the current files and retry.

For a project with unfinished upstream proofs, start with `start --cache "$CACHE"` and use [port and trial](projects.md). `trial` routes edits to a separate pool attached to the current draft graph. It can answer while `port` continues the scan. Imports, plans and results in that pool remain provisional. Start with one or two jobs on a memory-constrained machine. Use separate output folders for concurrent edits.

An idle worker picks up checks immediately. Requests that arrive while it is busy share the next batch. Use `start --window-ms 24` to deliberately wait for related submissions. Official builds retain a separate grouping window and wait for pending checks to finish.

## Windows import images and native tactics

For a project with stable, expensive imports, run the following once after startup.

```sh
python "$SKILL/scripts/lean_batch.py" prepare Paper.Main
```

Preparation packs the imported environment into local files. Large environments can take minutes to prepare and several GiB each. Use this for frequently reopened headers. On the next launch, the worker verifies the header, search roots and dependency stamps before replaying initializers. `restored`, `import_ms` and `startup_s` in the first JSON response distinguish import time and worker startup from proof work. A live worker already holds the environment. Avoid preparing the same header on every edit.

To compile common Mathlib tactics locally, stop the service and run these commands with a fully built trusted dependency cache. For the current project's own cache, use `.` for both paths.

```sh
python "$SKILL/scripts/lean_batch.py" tactics /path/to/cache-project
python "$SKILL/scripts/lean_batch.py" start --cache /path/to/cache-project
```

The optional build takes several minutes. It compiles generated C from eight entry modules including `Linarith`, `Ring`, `FieldSimp` and `NormNum` with their transitive dependencies. Check `native_tactics` in the returned status. Build the desired worker before preparing images. Each executable has its own image identity.

`start --cache` also works independently of native tactics. It verifies toolchain pins, Git package revisions and dependency lockfiles. For a clean TOML project, use [compile](compiler.md) to build prerequisites under `~/.leansprint/compiled`. This path supports dependency-aware rebuilds. The smaller `compile-imports /path/to/cache-project Paper.Main` command prepares local prerequisites under `~/.leansprint/libraries` with the official compiler for conventional single-root projects with default settings. A subsequent `start --cache` validates the selected library.

## Ownership and delivery

Use only locally generated images, executable code and caches from projects you trust. Keep packages and the toolchain immutable throughout a session. Some dependency checks rely on file sizes and modification times. Rebuild after edits preserving both. Use one trusted local account. Exit persistent clients with EOF. The owner stops the service with `python "$SKILL/scripts/lean_batch.py" stop`. Idle services exit after 20 minutes by default.

Use `audit.py` for a claim map or `lean_batch.py verify` for named modules. With an active service, these tools send the Lake build through the project queue, which drains preflight readers before replacing build outputs. Keep external builds and edits separate during delivery. Read [Delivery review](review.md) for the mathematical checks that follow.

With the matching dependency cache, `audit.py --replay Paper.Main --cache "$CACHE"` asks upstream Lean to check the strict private build's safe declarations. `audit.py --all Paper.Main --cache "$CACHE"` uses a separate upstream compilation and checks all theorem and axiom entries. Both operate outside the ordinary Lake output tree.
