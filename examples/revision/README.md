# Watch a paper revision pass Lean

From the repository root, run the following with Python 3.11+ and the pinned Lean 4.36.0 toolchain available through Elan.

```sh
python examples/revision/demo.py
```

The script works in a temporary directory. It needs no extra packages, running service, API key or private compiler.

1. Read the two written proofs in [paper.tex](paper.tex) and match the [declaration links](draft/links.md).
2. Look for proofs in [old](old). The [new draft](draft) renamed `head_step` to `amounts_cons`. The old induction fails at the rewrite. LeanSprint matches the helper's statement, proposes the new name and checks the induction and its downstream use.
3. Rebuild the assembled sources with upstream Lean, audit axiom dependencies and run `lake --wfail build`.

A successful run ends with `2 proofs reused, 0 holes, 0 axiom violations.` Both drafts keep their original contents. See [demo.py](demo.py) for the exact calls and [the project workflow](../../references/projects.md) for working on a larger revision.
