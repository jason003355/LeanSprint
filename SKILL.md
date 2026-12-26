---
name: leansprint
description: Help your AI agent write, compile, and check Lean 4 code faster. Use for paper formalization, porting proofs between versions, tactic failures, expensive Mathlib imports, incremental builds and theorem audits.
license: Apache-2.0
---

# LeanSprint

[Source](https://github.com/jason003355/LeanSprint) · [Apache 2.0](LICENSE) · [Attribution](NOTICE) · [Citation](CITATION.cff)

Minimize the number of times an agent has to wait for Lean, read an error and start over. Work from the trusted project root with its pinned compiler. Resolve `SKILL` to the absolute path of this directory. The bundled worker targets Lean 4.36.0. Use Python 3.11+ for the private project compiler.

## Start with the expensive work

- For a paper, read [From paper to declarations](references/formalization.md). [Index the written proofs](references/paper.md) with `paper`. Record definitions, quantifiers and intended types, including unnumbered arguments. Follow the written inference and prove its missing Lean steps. Test the hardest implication and one downstream use early.
- For a revision, identify the unchanged results and the changes in assumptions. Give the trusted old sources to `port`, `solve` or `draft` via `--from`. Keep the new statements fixed. A matching name only supplies a candidate proof.
- For linked modules, follow [Project workflow](references/projects.md). Launch `port --checkpoint` with a trusted matching cache. Start writing at the first `stream.jsonl` entry. Use `work` on groups of small files or `trial` for focused edits. Keep original lines stable. On `incomplete_draft`, fix the reported declarations together and resume.
- For a large clean checkout with a matching dependency cache, read [Compiler](references/compiler.md). Build the stable prerequisites once. Keep a single project service across edits. For a normal Lake project, use its existing build and start the service directly.

```sh
python "$SKILL/scripts/lean_batch.py" start
python "$SKILL/scripts/lean_batch.py" solve Paper.Main --split
```

Check the returned runtime and project. Reuse a running service. For `--cache` setup, shared clients and worker sizing see [Engine](references/engine.md). Work only with trusted projects, tactics and local caches. Keep private papers local.

## Choose one feedback loop

| Task | First action |
| --- | --- |
| A draft repeats a large amount of old code | Use [`compose`](references/paper.md) to build a separate checkout from shared source blocks, selected ranges and new declarations. Review the generated statements. |
| Several existing proofs broke | Use `recover Root --cache "$CACHE" --out ../case`. In `../case/draft` run `port Root --cache "$CACHE" --plans ../attempts --fix --out ../pass1`. Review `recovery.json` for the original diagnostics. |
| Linked modules with open proofs | Run `port Root --cache "$CACHE" --out ../pass1 --split --checkpoint`. Use `brief ../pass1 --attempts` as soon as the first report arrives. |
| A few proofs on a live draft | Use `trial ../pass1 --edits edits.json --out ../fixes`. Read `brief ../fixes --attempts`. Pass `--plans ../fixes` to the next `port` for integration. |
| Many modules to prove, alone or with authorized writers | Call `work ../pass1 --worker alice --group 4 --limit 24 --facts 4 --compact --source --paper ../paper.json --wait 120`. Omit `--paper` without an index. Submit a module-to-edits object with `work ../pass1 --submit TICKET`. Repeat the packet options. Keep `--wait 120` during a live scan to avoid polling. Read the same assignment without `--compact` for full signatures. |
| One large module dominates the queue | Use [`work --share-file`](references/projects.md#share-a-large-file) with distinct authorized writers. Each ticket owns specific proof lines. Keep the draft unchanged and submit only the assigned lines. |
| Writers on one shared queue | At the first open proof in the live scan, start one `finish Root --cache "$CACHE" --follow ../pass1 --out ../checked` alongside the writers. It compiles finished branches while `port` and the writers work, then runs the final audit. |
| A long branch closed across several reports | Run `prebuild Root --cache "$CACHE" --report ../fixes --report ../pass1` while writing the rest. |
| All modules have complete reports | Export shared work once. Use `finish Root --cache "$CACHE" --report ../work --report ../pass1 --out ../checked` to build and audit directly. |
| A long proof fails after a revision | Inspect `attempt.body_line`, `references` and `subgoals`. Submit just the [changed lines](references/projects.md#make-the-smallest-mathematical-correction) with `work` or `trial`. Use literal replacements for repeated changes and `revise` to prepare plans offline. |
| Alternative drafts using already checked imports | Use `sweep` and `brief --tree`. Each draft gets the saved dependencies. |
| A reviewed map of new claims | Run `draft claims.json`. Read open goals, including provisional ones downstream of unsolved claims. |
| Several incomplete proofs | Use `solve Module --split`. Inspect `pending` and its indices into `facts`. Supply one `--plan` for the whole module. |
| A long proof | Write the main inference, induction or witnesses as a proof outline. Leave routine steps as `sorry` inside the plan. Use `--split` to fill them and `--fix` for failing tactics. |
| A change to a checked proof | Use `iterate Module --stdin`. To try alternatives without editing the file use `solve Module --local --plan plans.json --split`. |
| One known edit, changed definitions or new imports | Run `check Module`. Use `--axiom Full.name` for a specific dependency report. |
| Independent attempts on one draft | Send a `batch` or `combine` alternative files. Keep one owner for writes and builds. Respect delegation permissions. |

Read [Proof plans and examples](references/proofs.md) for the exact commands. Keep the original draft and axiom list stable across retries. Use the returned source, proof passage and signatures. Group related `#check` requests into one in-memory check. Change only failed plan entries. When an obstruction repeats, isolate the missing implication or strengthen the induction hypothesis before trying more tactics. [Checking and repair](references/checking.md) covers goal inspection and timing.

## Finish

Prefer focused Mathlib imports when starting new files. For a finished legacy file with only `import Mathlib`, `finish ... --trim Paper.Bounds` can narrow its dependencies in the checked copy. Review exported API changes.

For a large private build, `audit.py --replay Paper.Main --cache "$CACHE"` rechecks local proof terms in the upstream kernel. Report skipped declarations. Use [Delivery review](references/review.md) for the official build, axiom audit and comparison against the paper. Keep provisional and replay results separate from delivery. Apply edits only after full preflight. Report unresolved claims, changes to assumptions and wall time to acceptance. Separate authoring, proof checks and final verification. Count overlapping work once.

Stop the service with `python "$SKILL/scripts/lean_batch.py" stop` when you own it and the last client is finished.
