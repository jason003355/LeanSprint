# How much time did LeanSprint save?

The clearest win was compiling many Lean modules against the same large imports. A second win was avoiding repeated work after a failed attempt. An agent still spent most of a timed writing session developing Lean proofs.

[Measurements](scale-windows.json) · [Compiler setup](../references/compiler.md) · [Agent workflow](../references/projects.md) · [Earlier interactive tests](latency.md)

The project times below end at the stated check. An upstream build here invokes stock Lean directly. A delivery that also requires the project's own Lake build, a reviewed map of expected types or a comparison with the manuscript takes additional time. Lake maintains its own build records.

## Compiling two research projects

| Build | Modules | Reused by both | Stock Lean | LeanSprint | Speedup | Outputs compared |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 218 | 0 | 50m 32s | 10m 57s | 4.61× | 1,090 |
| Revision | 603 | 217 | 47m 50s | 6m 53s | 6.94× | 3,015 |
| Second project | 1,096 | 0 | 2h 32m 21s | 26m 32s | 5.74× | 1,096 |

All 5,201 output file comparisons matched by SHA-256, including repeated files across revisions. The counts include Lean's compiled parts and IR files when present. The revision compiled 386 modules on each side. Each compiler kept its own cache.

We checked the outputs again after rebuilding the accelerated compiler. The final upstream audits examined 9,807, 14,359 and 9,592 theorem and axiom entries respectively. All three passed. Repeated names count once per module. For these names the audit reads the individual proof terms, since Lean allows two modules to prove the same theorem in different ways.

These are single development runs on Windows x64, i9-13950HX, 64 GiB RAM, Lean 4.36.0, three compiler jobs and four Lean threads per job. The same scheduler invoked each compiler directly with warnings treated as errors. The accelerated runs used the optional private compiler, prepared tactic objects and a shared read-only package pack. Package builds, tool installation, tactic compilation, authoring and final independent verification are separate costs. Preparing 58,618 package regions took 42 seconds and 11.24 GB here. The faster times include building the prefix indexes needed for that project.

This machine also ran other tasks. Cache warmth, available memory and scheduling matter. The two local research projects and manuscripts are private. The following commands measure your own projects. The aggregate data contains no manuscript excerpts or local paths.

### Where the time went

- Across five files the sum of median compile times was 77.18 s with stock Lean, 20.27 s with import and tactic changes, and 20.10 s with the kernel changes enabled too. Four samples per file. Most of the saving came before the kernel changes.
- On already loaded terms, alternating kernel replays took 14.9–17.3% less time across those files. Eight paired observations per file. These microbenchmarks isolate the expression visitors. Their percentages do not multiply the build speedups.
- In a separate loader experiment the median private memory commitment fell from 1,500 to 289 MiB. Median resident memory went from 978 to 960 MiB. The two metrics measure different things.
- After one proof edit in the 603-module graph, one module compiled and 602 were reused. The request took 12.75 s. This depends on byte-identical exported interfaces. A signature change can invalidate many more modules.

The optional native Mathlib setup compiled 986 C modules in 276.49 s. Checking the existing installation took 4.28 s. Linking a changed worker against the same archive took 63.66 s. Each setup produced the same compiler digest. These are three different setup operations.

### Does file layout matter?

We tested grouping short chains of files on disposable copies. The revision went from 603 to 539 modules and took 319.74 s versus 368.87 s with its existing layout. Both builds reused 217 modules. The second project went from 1,096 to 918 modules and took 1,541.92 s versus 1,832.87 s. The order of the two layouts was reversed on the second project. These are separate private builds with other work running.

The conservative experiment matched the names and normalized types of 17,591 and 9,671 declarations respectively. This comparison omits internal details. More aggressive grouping changed declarations or broke proofs. LeanSprint leaves existing file boundaries alone. In a new draft, consider keeping short consecutive lemmas that always change together in the same file.

## Writing and repairing proofs

### A revision with the statements supplied

We kept 217 unchanged modules and removed 2,591 proof bodies in 378 files of the revision. The entire graph had 603 modules. An earlier scan proposed 1,092 proofs in 828 s, with the first open task arriving at 26 s. Of these, 1,006 used earlier proofs and 86 came from search. The other 1,499 positions still needed work. The line-edit estimates below use this earlier run.

In the full integration test, the scanner proposed **1,093 of 2,591 proofs (42.2%)**. It transferred 1,007 from the older version and found 86 through search. Four scripted clients supplied the held-out answers for the other 1,498 positions in 356 modules. The first open report appeared after 29 s. Scanning and submitting answers overlapped and together took 1,045 s. An upstream build ran concurrently, along with other experiments. This measures a replay with known answers. A model would need additional time to write those proofs.

The upstream build started about 30 s into the exercise with only the 217 unchanged modules in its store. It compiled the remaining 386 and audited 14,371 theorem and axiom entries. No entry used an unapproved axiom. That build and audit took 3,397 s. Total elapsed time with the overlapping replay was about **57 minutes**. This includes the upstream compiler running in batches. The 1,045 s figure above ends before final verification.

We reconstructed all 2,591 positions and checked the assembled sources against the unmasked revision. Of 603 files, 227 matched byte for byte, 324 differed only in line endings and 52 changed only inside proof bodies after normalizing line endings.

The two upstream builds preserved all 17,591 original named declarations under comparison. We compared visibility, universe parameters, normalized types and non-theorem values, excluding private and internal names. The recovered build also exported six `eq_1` and five `congr_simp` lemmas. We checked all eleven names as downstream references in both builds. Lean resolved each with the same printed signature, including on demand in the original build. Counting repeated entries per module, there were 17 additions and five removals. All were generated lemmas. The two builds therefore differed in their lists of generated declarations.

We tested the single-graph scheduler described below by replaying the complete stream at ten times the recorded arrival rate. All 603 upstream units were already available. The final sources matched the previous recovery byte for byte and the same audit passed. This checks scheduling and cache reuse.

On a separate selection of 100 modules with no previous-version donor, 20 of 726 hidden proofs were filled automatically. Reuse depends heavily on the project. Neither sample was a random draw of papers.

Among 630 open positions with an eligible local reference, the combined suggestions included a reference used in the held-out proof 472 times, compared with 379 for the goal-based list alone. Each list had up to eight entries. At 98 positions their lengths differed. Truncating both lists to the shorter length at each position gave **462 versus 379** hits. This measures retrieval. An agent still has to write and check a proof.

### What the agent actually waited for

An agent worked through a 35-module chapter with 337 missing proof bodies. The first scan proposed 147. The agent supplied 190 more and revised failures. Upstream Lean accepted the assembled 75-module closure, and its axiom audit covered 3,627 theorem and axiom entries. The recorded session took **23m 34s**, including proof writing and overlapping builds. The original statements, project structure, package cache and old sources were already available. The agent had worked with this project before. The session used four suggested facts per goal. Source and paper excerpts were enabled in a separate replay below.

The chapter is a selected sample. In the full revision replay, these 190 goals averaged 281 characters, compared with 448 for the other 1,308. Their held-out proofs averaged 347 and 374 characters respectively. Length is only one measure of complexity. Extrapolating the chapter time to the entire paper would be unreliable.

A controlled replay used the same 190 first proposals and 26 corrections with the paper excerpts, source and four fact suggestions enabled. We split the files into sets of 18 and 17 and reversed execution order between the two sets. Final proof plans matched.

| Replay | Tool calls | Time inside calls |
| --- | ---: | ---: |
| One module per ticket | 53 | 125.24 s |
| Up to four modules per ticket | 20 | 57.25 s |

Grouping saved 68 seconds of tool time. The replay excluded model generation. During the original writing session, 59 valid submissions took 114.58 seconds together. One malformed request took another 0.30 seconds. Eliminating all 60 waits would still leave over 21 minutes.

In another replay, `work --compact` reduced the total response size from 599,038 to 404,553 characters across the same 20 calls. We checked the goal, attempt and fact-name data on every assignment and compared the final proof plans. Compact mode leaves out fact signatures and repeated source or paper passages on retries. Full details are available on request. The text reduction is not a measurement of model time or tokens.

### One writer versus four at recorded submission intervals

We recorded the gaps between a writer receiving a task and sending the next edits. These gaps include reading, debugging and other work. Each scripted client waited the original interval for its assigned module, then sent the recorded edits through `work`. Lean checked each proposal. LeanSprint applied some corrections automatically, so clients retried only the remaining failures.

Both configurations handled the same 190 first proposals and 29 retries in 54 submissions. Their recorded pauses totaled 1,056.52 s before overlap. The original 59 valid submissions included 39 retries and 1,171.50 s of gaps. We skipped one malformed request when choosing edits, but its time was part of a gap.

Timing starts before service startup and ends when the upstream source build and axiom audit return. Each run used four scan jobs, four interactive slots, three upstream jobs and a fresh store with the same 39 compiled dependencies. The build checked 36 more modules.

| Run order | One client, last submission | Four clients, last submission | One client, accepted | Four clients, accepted | Speedup to acceptance |
| --- | ---: | ---: | ---: | ---: | ---: |
| Four first, pilot | 1,231.83 s | 349.23 s | 1,283.45 s | 526.16 s | 2.44× |
| One first, release | 1,210.31 s | 336.49 s | 1,259.71 s | 481.71 s | 2.62× |

All four runs produced identical plans and identical bytes for all 75 source files. Compared with the original writing session, five selected proof bodies in three files differed. All 3,353 non-private, non-internal named declarations matched in both directions under the same comparison used for the full revision.

The pilot harness expected the historical 3,627 theorem and axiom entries. Its count assertion failed after the upstream checks succeeded. During the pilot we strengthened the audit to inspect each copy of a repeated theorem. We rechecked both sets of pilot outputs with the updated audit. Each contained 3,629 entries with zero violations. Both release runs used that same audit and passed the updated count and source checks.

The two four-client runs together took **60.4% less time** than the two single-client runs. In the release run four clients finished submitting in 336 seconds, then waited another 145 seconds for upstream verification. This replay measures how much of a known workload can overlap. It does not measure four models reading an unfamiliar paper, choosing proofs or coordinating changes. Background load and the last few dependencies affect the final wait.

### Start downstream modules during proof search

The old scheduler waited for a module's proof search to finish before starting a dependent file. The new one releases the closed provisional imports immediately. It keeps searches inside the same four-job limit and reports open proofs in dependency order. This change only affects unfinished projects.

| Scan of the same 35 modules | Previous scheduling | Overlapping declarations and search |
| --- | ---: | ---: |
| New scheduler first | 244.18 s | 127.85 s |
| Previous scheduler first | 219.23 s | 114.95 s |

These are elapsed command times. Both pairs saved about 48% on this chapter. The plans, open positions per file, and lists of blocking dependencies matched. The first open result arrived after 26–32 s. The scan had 190 open proof positions at the end. Agent writing and the upstream build are separate.

### Reusing the running Lean process

We replayed the 190 known answers as the 35 modules became ready, with four in-process clients and four interactive slots. Previously only the first four modules could pass their running Lean process to a writer. Now a completed draft can free its slot for a later handoff.

| First method tested | Lean launches | Median submission | Sum of submission times | Scan and submissions together |
| --- | ---: | ---: | ---: | ---: |
| Initial handoffs first | 66 → 35 | 4.34 → 1.06 s | 143.16 → 41.25 s | 127.93 → 125.35 s |
| Continuous handoffs first | 66 → 36 | 3.82 → 1.08 s | 129.29 → 42.71 s | 121.51 → 122.68 s |

Arrows show the previous method followed by continuous handoffs. All 35 plans matched the accepted proofs in every run. Individual submissions finished sooner, but most ran during the scan. The combined elapsed time barely changed.

### How much text can an agent reuse?

Of the 1,499 open proofs in the larger revision, 592 already had a failed attempt. Using the known finished proofs, we chose the shorter of a full replacement and a list of line edits. Line edits won 373 times. All 1,499 reconstructed proposals matched their targets. Compact JSON shrank from 591,449 to 415,489 characters. This is a retrospective estimate. The agent in the 35-module session already used short literal replacements. Adding line edits to those recorded submissions would have changed 42,677 characters to 41,861.

### Checking many proposals in one file

On the second project, the worker reused the draft's parser positions and command states to isolate proof trials. Two disjoint sets of 271 correct proposals took 56.64 and 62.68 s with the earlier worker, then 55.00 and 49.85 s with the new one. The second pair ran in reverse order. For 34 deliberately invalid proposals per set, the corresponding times were 2.15 and 2.59 s versus 0.51 and 0.56 s. All choices and error responses matched. These times exclude loading the draft.

We also removed 1,357 proofs from one large file and supplied the original as the donor. Checking individual proposals and then the whole file took 754.50 s. Checking all 1,357 first choices together and comparing against the original statements took 469.47 s. Each run reproduced the same decoded source and reused the same upstream build, with 2,470 theorem and axiom entries audited. This is a best case for proof availability. Each method ran once under different background loads. The [joint check](../references/proofs.md) still checks individual alternatives when the combined proposal fails.

### When to start the upstream build

We replayed the same 35 completed modules at the original submission times after the first scan. Both independent stores started with the same 39 compiled dependencies. The final submission arrived after 1,157 s. An earlier version of `finish --follow` built ready branches in successive batches. The final build reused 72 of 75 modules and compiled three. Starting the build after the last submission left 36.

| Strategy | Wait after the last submission | Submission schedule plus wait |
| --- | ---: | ---: |
| Wait for every proof, then build | 348.28 s | 25m 05s |
| Build ready branches during writing | 88.98 s | 20m 46s |

Both runs passed the same upstream audit and produced the same 75 source files byte for byte. The observed reduction was 74% in the final wait and 17% across this replay. The timing starts after the initial scan. This was one scheduled replay per strategy with other work on the machine. It does not measure contention between actual writers and the compiler. The earlier live session already used manual prebuilds.

### Keeping one upstream build open

The current `finish --follow` carries one dependency graph through the entire verification. We replayed the same 35 completed modules at 28% of their original timestamps to test faster submissions. Each run began with 39 cached units. Three compiler jobs built 36 more. The last submission arrived at 324 s, with at most 0.015 s of scheduling drift between paired submissions.

| First method tested | Build calls | External dependency checks | Wait after the last submission | Total elapsed |
| --- | ---: | ---: | ---: | ---: |
| Batches first | 9 → 1 | 19 → 3 | 165.25 → 125.13 s | 489.24 → 449.12 s |
| Single graph first | 11 → 1 | 23 → 3 | 117.06 → 109.53 s | 441.06 → 433.53 s |

Arrows go from batches to a single graph. The scheduler re-parses the import header of each completed source. It checks dependency stamps at build start, build end and after the axiom audit. Both pairs produced the same 75 sources and passed the same audit. Across the two pairs, the final wait fell 17% and the entire replay took 5% less time. Background load varied. These runs used a faster submission schedule than the preceding experiment.

### Four clients working on the same files

We ran the 35-module chapter twice with four scripted clients using the 190 known successful proposals. Each ticket reserved up to three lines within a module. In both runs `finish --follow` started during the scan. The clients shared 29 and 28 modules respectively, took 76 tickets, and covered each open position once. The assembled 75 sources matched the accepted session byte for byte in both runs. Upstream Lean checked 3,627 theorem and axiom entries each time.

Polling for assignments every 2.5 seconds while idle took 285 writer calls. Waiting inside `work --wait` took 80 calls. This difference depends on the polling interval and how fast clients submit their answers. The test measures queue traffic and correctness with known proof terms. It gives no estimate of the writing speed of four models.

### After interruptions

| Experiment | Elapsed | Work repeated |
| --- | ---: | --- |
| Earlier 603-module scan with a saved checkpoint | 946.76 s | 378 files searched |
| Resume unchanged | 30.55 s | No search |
| Resume with one local edit | 21.93 s | One file searched |
| Six injected declaration errors in separate branches | 1,158.96 s | All six reported together, 23 dependents deferred |
| Resume after fixing the six errors | 130.04 s | 574 modules reused, 24 files searched |
| Independent rerun of the corrected draft | 1,158.87 s | 378 files searched |

The corrected rerun and the resumed run produced identical plans for all 378 files. The earlier checkpoint series used a different search version. In another test, `recover` isolated 14 failing proof terms across four files in a 386-module closure. It took 78 s to expose the failures. Proof repair took additional work.

### Starting from a written argument

The manuscript reader found 97 labelled results and 91 proof blocks across the two papers, with links to 234 distinct Lean declarations. Some labels lack explicit proof environments. Check the links and any unnumbered arguments manually. Packing the revision draft with shared blocks reduced its 1,120,753 source characters to 851,899 compact JSON characters. The second project's finished source compressed by 8%. These are representation sizes, not model token or time measurements.

A smaller fresh-writing trial used two mathematical excerpts, four statements and three files, with no reference Lean proofs supplied in the exercise. The agent had read the arguments before timing. Two rounds of proposals passed the provisional checks in 117 s from the start of the exercise. The final upstream audit accepted all four. This trial covered selected mathematical implications.

For these two new files, `finish --trim` reduced 11,125 imported modules to 3,772 and 3,358. It rechecked the selected imports and compared local declarations before the strict build. The initial finish took 454 s with the full imports and 67 s with narrow imports. A separate run with fresh module stores took 77.51 s, 724.55 s, 131.74 s and 90.64 s in narrow/full/full/narrow order. The variability was large. Neither complete research project used bare `import Mathlib` in this way.

## Checking the compiled terms

The upstream replay helper runs on the stock toolchain. It groups proofs with shared prerequisites and overlaps the external axiom walk. The older scheduler grouped by declaration order. The tests used the same compiled inputs, with the order reversed for the second pair.

| Project | Older grouping | Dependency grouping | Safe declarations | Theorems | Skipped implementations |
| --- | --- | --- | ---: | ---: | ---: |
| Revision | 154.64 / 176.52 s | 130.65 / 155.23 s | 21,706 | 14,359 | 31 |
| Second | 82.97 / 82.70 s | 46.98 / 48.89 s | 12,994 | 9,592 | 26 |

The replay counts, dependency counts, duplicate theorem counts, skipped names and axiom sets matched the serial checker. All runs reported `propext`, `Classical.choice` and `Quot.sound`. See [verification scope](../references/compiler.md#verify) for the treatment of unsafe and partial implementations and the separate source build.

## Run on your own project

After installing the Windows compiler, try the verification step on the bundled example. Run these commands from the repository root.

```sh
cd examples
python ../benchmarks/project.py Triangle.Main --cache . --jobs 1
```

Both compilers should build three modules with `different=0`. This small project checks installation. It has no Mathlib dependency and does not exercise the large-import optimization.

Set `SKILL` to the checkout and `CACHE` to the prepared dependencies. Use a trusted clean source checkout matching the [compiler requirements](../references/compiler.md). The project benchmark creates fresh per-compiler stores. Omit `--previous` for one project. Repeat with `--fast-first` to test ordering effects.

```sh
python "$SKILL/benchmarks/project.py" Paper.Main --cache "$CACHE" --previous ../previous --jobs 3 --threads 4
python "$SKILL/benchmarks/kernel_replay.py" --cache "$CACHE" --library "$LIB" "$LIB/Paper/Main.olean"
```

For a proof-recovery test, start in a verified project and keep its unmasked official build in `REFERENCE`. Inspect which proofs the masking script selected. The exercise keeps the new statements and hides selected proof bodies.

```sh
python "$SKILL/benchmarks/mask.py" --previous ../previous --out ../masked
cd ../masked
python "$SKILL/scripts/lean_batch.py" port Paper.Main --from ../previous --cache "$CACHE" --split --checkpoint --out ../scan
python "$SKILL/benchmarks/retrieval.py" ../scan --reference "$REFERENCE"
```

An incomplete scan returns a nonzero status. Inspect `port.json` and [continue the exercise](../references/projects.md). Use the [small runnable example](../examples/revision) for a public test without Mathlib.
