# LeanSprint

**Help your AI agent write, compile, and check Lean 4 code faster.**

[Download v0.3.0](https://github.com/jason003355/LeanSprint/releases/download/v0.3.0/LeanSprint-0.3.0.zip) · [Try the demo](examples/revision) · [Compiler setup](references/compiler.md) · [Benchmarks](BENCHMARKS.md) · [Apache 2.0](LICENSE)

![Build times for the same Lean sources. Speedups were 4.61×, 6.94× and 5.74×.](scale.svg)

These are single build measurements on Windows x64 with Lean 4.36.0, prepared dependencies and the optional compiler. All 5,201 output comparisons matched byte for byte. Setup, proof writing and final audits are excluded. [See the measurements and limitations](benchmarks/scale.md).

## Start with a paper or a revision

- **Write** from the paper’s statements and proofs. With the new statements supplied, LeanSprint proposed 1,093 of 2,591 missing proofs in one revision.
- **Compile** finished modules while your agent works on the remaining proofs.
- **Check** the assembled project with upstream Lean, compare claim types and audit axioms.

## Install in Codex

Install Python 3.11+, Git and [Lean with Lake](https://lean-lang.org/install/). Download [LeanSprint-0.3.0.zip](https://github.com/jason003355/LeanSprint/releases/download/v0.3.0/LeanSprint-0.3.0.zip) and run it directly from your download directory.

```sh
python LeanSprint-0.3.0.zip
```

The installer uses `~/.codex/skills/leansprint` by default and leaves existing installations intact. To install from source instead, clone the repository into your skills directory.

```sh
git clone https://github.com/jason003355/LeanSprint.git "$HOME/.codex/skills/leansprint"
```

Open a new Codex thread in your project and try this request.

> Use $leansprint to formalize this paper. Reuse proofs from the previous version and verify the result with Lake.

From the installed skill directory, run `python examples/revision/demo.py` with stock Lean 4.36.0. The demo repairs an induction after a helper is renamed and verifies both proofs with Lake. It needs no Mathlib download.

[Skill guide](SKILL.md) · [Project workflow](references/projects.md) · [Related tools](benchmarks/related-work.md) · [Build the ZIP](distribution/README.md)

## License and citation

LeanSprint v0.3.0 is open source under the [Apache License 2.0](LICENSE). You may use, modify and redistribute it under those terms. See [NOTICE](NOTICE) for attribution, the [Lean 4 notices](scripts/kernel/NOTICE) and the [earlier MIT grant](licenses/LeanSprint-v0.1.0-MIT.txt).

Created by [Zihang Yin](https://github.com/jason003355). [Cite LeanSprint](CITATION.cff).
