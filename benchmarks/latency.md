# Prepared imports and proof edits on Windows

Two local Lean 4.36.0 projects, five private modules, one Windows x64 i9-13950HX machine and four Lean threads per worker. The [raw observations](latency-windows.json) include source and binary hashes. A1–A2 share one project. B1–B3 share the other. The source papers and their proofs remain private.

## Measurements

Times are in milliseconds. The table shows medians across both passes for imports and edits, and a separate pass for the small theorem. The baseline uses revision `fa72f07`. Both versions use the same pinned dependencies and native tactic inputs.

| ID | Lines¹ | Import | Full, early | Prefix | Full, late | Theorem |
| --- | --- | --- | --- | --- | --- | --- |
| A1 | 46, 47, 100 | 176.5 → 66.5 | 489.3 → 483.4 | 47.8 | 162.4 → 170.0 | 15.7 → 18.9 |
| A2 | 40, 40, 163 | 236.5 → 55.0 | 1192.5 → 1209.7 | 301.4 | 150.6 → 149.9 | 40.2 → 38.4 |
| B1 | 90, 90, 509 | 263.5 → 87.0 | 1226.5 → 1254.4 | 119.8 | 118.3 → 114.8 | 41.2 → 37.9 |
| B2 | 31, 31, 122 | 316.5 → 92.0 | 588.9 → 571.2 | 77.0 | 45.0 → 39.1 | 20.7 → 18.8 |
| B3 | 34, 34, 721 | 285.5 → 92.0 | 2310.5 → 2260.3 | 29.8 | 176.8 → 164.4 | 48.7 → 43.2 |

¹ Early edit, last line of the edited proof and late edit. Arrows show before → after.

- **Prepared imports.** The median of 50 restores fell from 229 to 64.5 ms. 35 of 50 took at most 100 ms. The 95th percentile was 125 ms. Worker launch through readiness took 160.9 ms at the median, including the import. The project service, native build and initial preparation are separate. The five new images use 10.61 GB in total. Individual preparation took 93–218 seconds with up to two concurrent preparations.
- **Small edits.** Changing the last of 100 definitions took 46.6 → 9.0 ms across 30 requests per version, including the local Python dispatcher. Lean reported 8 → 6.5 ms internally. Eliminating the 24 ms batch window removes the deliberate delay. The two new request medians were 13.9 and 6.3 ms. Only 15 of 30 met the 10 ms bound.
- **Small theorem.** Appending a short theorem after the paper took 39.7 → 37.8 ms across 25 samples per version. Existing proofs near the end of the files often required more work.
- **Early proofs.** The new prefix check took 74.2 ms across 50 trials. 40 finished within 200 ms. All ten A2 trials exceeded 200 ms on a nonlinear arithmetic step. A prefix result covers only the text through the selected line and omits the final file-wide axiom request. Whole-file preflight still costs about a second at the median (1,011.5 → 1,004.2 ms). Late edits took 116.3 → 114.8 ms. Both full checks still elaborate affected downstream commands. Treat these small differences as noise.
- **Duplicate goal trials.** On the installed service, five three-tactic requests executed 15 trials. Immediate repetition at the same positions and snapshots executed zero additional trials. Reordered or overlapping lists reuse only identical tactics from the last batch. This avoids redoing their type inference. Distinct goals still use Lean's normal inference machinery.

The two passes show considerable machine-speed variation. The median of an even number of samples can fall between two clusters. These numbers characterize this machine and workload. They do not predict the duration of a complete paper formalization.

## Three fixes in one request

The same current worker checked three alternatives per module. One path tried them serially against the entire file. The other used a single `repair` request with three parallel prefix checks and one full preflight for the winner. Both began with a warm, checked original in a new worker. The first two candidates failed in every case. The third passed, including the requested axiom report. Each run also confirmed that submitting the selected text again was a cache hit.

| ms | A1 | A2 | B1 | B2 | B3 | Total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Serial | 1972.1 | 6891.2 | 4965.7 | 2198.9 | 8839.4 | 24867.3 |
| Repair | 919.0 | 2754.8 | 1753.3 | 848.0 | 2940.6 | 9215.7 |

This single paired pass measures local request time with no AI generation or official build. It favors repair when several plausible fixes need testing and the proof is early in a long file. A single correct edit should go straight to `check`. The gain comes from doing fewer complete passes. It does not measure a speedup of Lean's kernel.

To repeat this comparison, use the current checkout command below with `--repair --rounds 1`. Run repair first for A2 and B2 by adding `--repair-first`. The alternatives are `exact True.intro`, `skip`, and the original tactic prefixed with `first |`. Select a proof on which the first two fail and the third succeeds.

## Reproduction

Use [latency.py](latency.py) from a trusted project with the pinned toolchain and a matching built dependency cache. In each checkout build the native worker and tactics once, prepare the same module, and stop the service. See the [engine guide](../references/engine.md). For comparisons, point `--before` to the baseline checkout's `scripts` directory. Omit it for the current version.

From the bundled `examples` directory run both variants of the small edit test.

```sh
python -B ../benchmarks/latency.py --simple --rounds 15 --before "$BASE/scripts"
python -B ../benchmarks/latency.py --simple --rounds 15
```

For a paper, choose two lines that each start a complete tactic, either after indentation or after an inline ` := by `. The prefix ends at the last line of the early proof. Pass a fully qualified exported declaration for the full check. Substitute the corresponding module, declaration and source lines for your project.

```sh
python -B "$FLOW/benchmarks/latency.py" --cache "$CACHE" --module "$MOD" --axiom "$DECL" --early 46 --end 47 --late 100 --rounds 5 --before "$BASE/scripts"
python -B "$FLOW/benchmarks/latency.py" --cache "$CACHE" --module "$MOD" --axiom "$DECL" --early 46 --end 47 --late 100 --rounds 5
```

Reverse the order for the second pass. The five small-theorem samples per version come from a separate pass with `--ordinary` on modules importing real-number order. Each adds a distinct theorem proving transitivity using `exact h.trans k`. The paper tests time a fresh worker for every restore, then compare the same edits with `first |` inserted before the original tactic. Every timed edit branches directly from the original checked snapshot. No completed result is reused. The edit timers include the worker pipe round trip. They exclude client startup, source planning and the final Python diagnostic formatting. The additional single service requests in the JSON record the transition from prefix to full preflight.

The official compiler check ran separately from timing. Pass `--oracle` to reproduce it. The stock Lean executable checked original sources, both valid edits and an invalid `exact True.intro` replacement through stdin with warnings as errors and exact axiom reports. All 15 valid cases passed. All five invalid cases failed on the changed line. The originals remained unchanged. This covers the five modules with prepared imports. A release still needs a clean official project build and review of the statements.
