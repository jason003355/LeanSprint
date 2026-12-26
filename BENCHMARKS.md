# LeanSprint build measurements

| Project | Modules | Reused by both | Stock Lean | LeanSprint | Speedup | Files compared |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Original | 218 | 0 | 50m 32s | 10m 57s | 4.61× | 1,090 |
| Revision | 603 | 217 | 47m 50s | 6m 53s | 6.94× | 3,015 |
| Second project | 1,096 | 0 | 2h 32m 21s | 26m 32s | 5.74× | 1,096 |

The two private research projects ran on Windows x64 with an i9-13950HX, 64 GiB RAM and Lean 4.36.0. The scheduler ran up to three jobs, each with four Lean threads. Each row represents one build per compiler. Both compilers used the same scheduler, source files and warning policy, with independent caches. Both reused 217 modules on the revision, so each compiled 386 modules.

The optional compiler used prepared dependencies, native tactics and a read-only package pack. Preparing that pack took 42 seconds and 11.24 GB. The times in the table include project prefix indexing. They exclude dependency builds, tool setup, tactic compilation, proof writing and the final independent audits. The slower and faster builds produced matching SHA-256 digests in all 5,201 file comparisons, including files compared again on the revision.

The results apply to the compiler shipped through the setup scripts. The measurements come from the earlier compiler runs. The compiler code is unchanged in v0.3.0. Machine load, cache state and the import graph affect timings.

On a separate revision task with the new statements supplied, proof transfer and tactic search proposed 1,093 of 2,591 missing proofs. Of these, 1,007 transferred from old sources and 86 came from proof search.

[Full measurements and reproduction commands](benchmarks/scale.md) · [Benchmark data](benchmarks/scale-windows.json) · [Public example](examples/revision)
