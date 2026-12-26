# LeanSprint

**Help your AI agent write, compile, and check Lean 4 code faster.**

[**Download LeanSprint v0.2.0 · Free ZIP**](https://github.com/jason003355/LeanSprint/releases/download/v0.2.0/LeanSprint-0.2.0.zip) · [Release notes](https://github.com/jason003355/LeanSprint/releases/tag/v0.2.0) · [License](LICENSE)

![Build times for the same Lean sources. Speedups were 4.61×, 6.94× and 5.74×.](scale.svg)

These are single build measurements on Windows x64 with Lean 4.36.0, prepared dependencies and the optional compiler. All 5,201 output comparisons matched byte for byte. Setup, proof writing and final audits are excluded. [See the benchmark details](BENCHMARKS.md).

## Start with a paper or a revision

- **Write** from the paper's statements and proofs. For a revision, reuse matching proofs and repair changed steps.
- **Compile** finished modules while your agent works on the remaining proofs.
- **Check** the assembled project with upstream Lean, compare claim types and audit axioms.

## Install in Codex

Install Python 3.11+, Git and [Lean with Lake](https://lean-lang.org/install/). Download the official ZIP above. In the download directory, run the ZIP directly with Python.

```sh
python LeanSprint-0.2.0.zip
```

The installer shows the terms before copying the skill to `~/.codex/skills/leansprint` by default. It keeps existing installations intact. For a manual install, extract the ZIP and copy the `leansprint` folder into your skills directory. GitHub's automatic source archives contain only the public project materials.

Open a new Codex thread in your project and try this request.

> Use $leansprint to formalize this paper. Reuse proofs from the previous version and verify the result with Lake.

The package includes a [two-proof demo](#try-the-demo), the skill guide and instructions for the optional Windows compiler in `references/compiler.md`.

### Try the demo

From the installed `leansprint` directory, run the following with stock Lean 4.36.0. No Mathlib download is needed.

```sh
python examples/revision/demo.py
```

The demo repairs an induction after a helper is renamed, checks two proofs and runs `lake --wfail build`.

## Share the official link

Free for personal, academic and commercial use. Share [the official download page](https://github.com/jason003355/LeanSprint/releases) with others. Redistribution of the new package, including renamed or modified copies, requires written permission. Earlier MIT material and Apache-licensed Lean components retain their [separate rights](LICENSE).

Created by [Zihang Yin](https://github.com/jason003355).
