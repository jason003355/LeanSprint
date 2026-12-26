# Related work

Checked on 26 December 2026. These are comparisons of documented features. Only the [measurements](scale.md) on the same inputs and machine support performance comparisons.

## Proof authoring

- [Lean 4 Skills](https://github.com/cameronfreer/lean4-skills/blob/main/plugins/lean4/commands/formalize.md) drafts statements from paper sources and guides proof attempts. [Lean Blueprint](https://github.com/PatrickMassot/leanblueprint) connects written mathematics with Lean declarations.
- [EPFL LARA's LeanFlow](https://github.com/epfl-lara/LeanFlow) coordinates provers, repairs proofs and checks formalization against the source. Its [storage guide](https://github.com/epfl-lara/LeanFlow/blob/main/docs/storage.md) describes reuse of dependencies and local imports. [Formal-Math-Reasoning/leanflow](https://github.com/Formal-Math-Reasoning/leanflow) provides a Python interface and server.
- [Lean REPL](https://github.com/leanprover-community/repl) exposes environments and tactic states. [LeanProbe](https://github.com/epfl-lara/LeanProbe) reuses prefixes and tests proof alternatives. [Lean LSP MCP](https://github.com/oOo0oOo/lean-lsp-mcp) also offers multiple attempts at a position.

The workflow to evaluate here is a paper revision across linked modules. A writer can start with the first open module during a scan, amend a failed old proof, and hand checked source text to an upstream build while other proofs are open. Declaration-only imports are explicitly provisional. Final acceptance requires the assembled source and its own dependency checks.

## Compiler and kernel

- [Dan Romik's optimizations](https://github.com/danromik/lean-optimizations) cover importing Mathlib, sharing indexes, snapshots and compiled tactics. [slean](https://github.com/vjeux/slean) provides an accelerated toolchain, package packs and a REPL. Their machines, formats, targets and measurements differ.
- Lean itself supports [incremental snapshots](https://github.com/leanprover/lean4/pull/14027) and [kernel replay](https://github.com/leanprover/lean4/blob/master/src/Lean/Replay.lean). [LeanChecker](https://github.com/leanprover/lean4/blob/master/src/LeanChecker.lean) uses that replay mechanism.
- Upstream has [inline traversal caches](https://github.com/leanprover/lean4/pull/15930), a [flat cache for small replacements](https://github.com/leanprover/lean4/pull/17397) and [early reuse during substitution](https://github.com/leanprover/lean4/pull/17511). These ideas have public precedents. For current Lean development, also see [batched argument checking](https://github.com/leanprover/lean4/pull/17516) and [cache reuse across binder scopes](https://github.com/leanprover/lean4/pull/17517).

This implementation targets the pinned Windows x64 Lean 4.36.0 toolchain. It combines an aligned pack of original Lean regions, shared import tables keyed by exact dependency prefixes and visibility, native tactics and source-level reuse across revisions. The [compiler guide](../references/compiler.md) describes the constraints. Comparisons against that release do not measure a gain over the current upstream development branch.
