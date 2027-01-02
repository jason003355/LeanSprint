# Private compiler and project builds

Use this route for repeated builds of trusted Lean 4.36.0 proof projects. The accelerated driver targets official Windows x64 Lean, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. It installs under `~/.leansprint`. The user's Elan toolchain stays in place. The portable [project service](engine.md) also runs on other platforms.

## One-time setup

Use Python 3.11+, Git, `curl.exe`, `tar.exe` with zstd support and the official toolchain's Lean, Clang and linker. Work from the project directory. Resolve `SKILL` to the installation directory. `CACHE` is a trusted built checkout with the same toolchain, package URLs and locked Git revisions. Verify the build settings and free disk space.

```sh
python "$SKILL/scripts/kernel.py" --fetch
python "$SKILL/scripts/lean_batch.py" tactics "$CACHE"
python "$SKILL/scripts/lean_batch.py" pack "$CACHE"
python "$SKILL/scripts/checker.py"
```

- `kernel.py` fetches pinned Lean sources and compiler header packages, verifies the inputs and builds the worker and `lean-fast.exe`. For offline builds pass `--source DIR --packages DIR` with a checkout and the four archives listed in `scripts/kernel.py`.
- `tactics` is optional. It needs the generated C files of a matching Mathlib build and can take several minutes. Run it once before preparing images. A project without Mathlib can use the base compiler. The setup command reports `reused=worker` for an intact matching installation and `reused=archive` when a different worker can link the existing native tactic objects. A fresh compilation reports `reused=none`. The archive is stored under `~/.leansprint/tactics/objects` and checked by SHA-256 before linking. Treat the local cache as trusted.
- `pack` is optional. It collects the existing v2 Lean regions into an aligned file for sharing. Our Mathlib installation used about 11.2 GB. Preparation and initial dependency builds are separate costs. Rebuild when the dependency tree changes.
- `checker.py` is optional. It uses the pinned upstream Lean and `leanc` to compile the independent replay helper, linking only against the official toolchain. It leaves that toolchain intact. The default replay command runs the same Lean source through the upstream interpreter when the compiled helper is absent.

Keep the project service stopped during setup. For a single command with the active Lake environment use `python "$SKILL/scripts/lean_batch.py" lean -j4 -DwarningAsError=true Paper/Main.lean`. Inside an existing `lake env` add `--direct` immediately after `lean`. For a matching prepared project use `lean --cache "$CACHE"` before the Lean arguments. The Python launcher sets up the standard library path for the private executable.

## Compile a clean project

The private graph supports ordinary Lake TOML proof libraries rooted in the project directory and pinned Git packages. Use Lake for custom plugins, nonstandard layouts, native targets, generators, or project-specific build actions. The private graph keeps its own outputs and requires the project's `.lake/build/lib/lean` to be absent. Preserve any existing Lake build and use a separate clean checkout if needed.

```sh
python "$SKILL/scripts/lean_batch.py" compile Paper.Main --cache "$CACHE"
python "$SKILL/scripts/lean_batch.py" start --cache "$CACHE"
python "$SKILL/scripts/lean_batch.py" check Paper.Main --axiom Paper.main
```

Lean reads the import headers. The scheduler gives priority to long dependency chains and runs up to three modules at once with four Lean threads each by default. Adjust `--jobs` and `--threads` to fit available memory. When a file is changing, compile its stable prerequisites first. Use [proof plans](proofs.md) on drafts.

Run `compile` again after saving a group of edits. The active service waits for in-flight checks before publishing changed artifacts. Extending a compiled branch preserves unchanged imports and their readers. Keep earlier targets in the command when adding an independent branch. Dropping a module from the closure requires a fresh library. A check with a new header can still start a new worker. Inspect `workers_kept`, `workers_closed` and `stats`.

The cache key covers the source, flags, pinned environment, compiler executable and dependency signatures. A modern private proof change can leave the public artifacts byte-identical. Legacy and `import all` dependencies account for private changes. A failed build retains the last published library and can reuse successful individual units on the next attempt.

## Verify

To give an upstream build a head start on a large unfinished project, use `prebuild Paper.Main --cache "$CACHE"`. It compiles the closed branches and defers open ones. Include `--report` for completed proposals from [port or trial](projects.md). Each unit still needs an exact key match during final integration.

```sh
python "$SKILL/scripts/audit.py" --replay Paper.Main --cache "$CACHE"
python "$SKILL/scripts/lean_batch.py" compile Paper.Main --official --cache "$CACHE"
python "$SKILL/scripts/audit.py" --all Paper.Main --cache "$CACHE"
python "$SKILL/scripts/audit.py" claims.json --cache "$CACHE"
```

Choose the check that matches the question. Each audit command obtains the build it needs.

- `--replay` requests a strict private build. A separate, unmodified Lean process imports the external packages once. It reads local compiled declarations as data, including the private parts, and replays safe declarations in dependency order. Duplicate generated proofs must match in type and universe parameters and check again under fresh names. The audit walks the actual constants used by the replayed terms to collect axioms. Inspect `checked`, `theorems`, `duplicates` and `skipped`. The latter lists unsafe and partial implementation declarations. This scope covers the terms, independent of the tactics used to elaborate them. The frontend and source interpretation still need an upstream build.
- `--official` uses the upstream compiler with a separate set of build records. For matching inputs, inspect `compared` and `differing`. If no comparison is reported, the source sets or dependencies may differ.
- `--all` imports the built roots once using legacy visibility, checks coverage of the local module graph and collects axiom dependencies for theorem and axiom entries, including private and generated ones. Counts are per module. When several modules define the same theorem, the audit examines each copy's proof and type. Violations for the same name are combined. The permitted set is `propext`, `Classical.choice` and `Quot.sound`.
- A claim map checks each exporting module independently. With `--cache` successful upstream import checks can be reused for the same official unit and exact test source. The current axiom policy is re-evaluated on the recorded output. A change to the expected type forces a fresh import test.
- For delivery use the project's required Lake build and [review](review.md). Axiom checks alone do not establish the paper's meaning or coverage.

## Implementation and scope

Kernel replay estimates how much work terminal proofs share, then groups them into up to four branches. The exact dependency graph determines which declarations need to run together. Each branch starts from an immutable upstream-checked environment containing its shared prerequisites. Mutually dependent declarations stay together. The walk for external axioms overlaps kernel checks. Source compilation remains a separate operation.

The C++ changes reduce allocations during expression comparison and substitution. Only substitution visitors skip subtrees where the bound variables are absent. The private Lean importer can share a verified package prefix within a build. It keeps the original ordering, visibility flags and hash-table capacities. A region is mapped read-only only if the v2 addresses and dependencies align. Relocation still uses the ordinary writable copy-on-write path. Per-environment memoization avoids repeating local theorem dependency walks for `#print axioms`.

The compiled objects, import images and package packs are trusted local caches. Some change detectors use file metadata. Keep external libraries immutable during the session and regenerate affected caches after out-of-band changes. The private compiler is experimental. The upstream build is the independent check.

The Lean changes in `scripts/kernel` are based on the pinned Lean source and carry the included [Apache 2.0 license](../scripts/kernel/LICENSE). LeanSprint is distributed under [Apache 2.0](../LICENSE). See [NOTICE](../NOTICE) for attribution and the [earlier MIT grant](../licenses/LeanSprint-v0.1.0-MIT.txt).
