# Extended LeanSprint workflows

Use these routes for multi-stage assignments. Commands are subcommands of the installed skill's `scripts/lean_batch.py`.

## Formalize a paper from scratch

1. Read the [paper workflow](formalization.md) and the user's acceptance criteria. Extract [proof steps](windows.md#paper-to-draft) with `outline SOURCE --out steps.json --index index.json`. Confirm the statement, citations and proof boundaries against the text. For a PDF, run `paper paper.pdf` to locate headings, then `paper paper.pdf --pages 2,5-7 --images ../pages` to check the actual formulas. Use the [local index](paper.md) when reusing passages. Track each requested result, its precise hypotheses, a public Lean name, and the proof obligation still open.
2. Fix the main theorem's type from the paper before designing helper lemmas. Check it early with `python "$SKILL/scripts/audit.py" claims.json --preflight "Theorem 2"` using a [typed claim map](formalization.md#capture-the-intended-statement). Prove the hardest implication and one downstream use together. Check boundary cases. For algorithms, connect the claimed bound to the steps of the actual construction.
3. Run `find Name1 Name2` for library signatures and defining modules. Start shared files with focused imports. Group nearby lemmas that use the same context. Let independent branches import their common prerequisites directly.
4. Check complete edits with `check Module --suggest`. For a repeated mismatch supply the missing function, predicate or type explicitly. Use [`check Root --inputs Theorem1 Theorem2`](checking.md#review-shared-assumptions) to spot shared assumptions before building more results on them. Inspect `plan Root` and settle file boundaries before launching an expensive build.

## Work on an existing project

- For a [revised checkout](windows.md#revision), start in the new root. Run `migrate Root --from OLD --cache CACHE --claims claims.json --out ../revision`. Omit `--claims` when no type map is available. Read `migration.json` for the verified imports, blocked modules and changes. A matching name only supplies a candidate proof.
- For linked modules, follow [Project workflow](projects.md). Launch `port --checkpoint` with a trusted matching cache. Start writing at the first `stream.jsonl` entry. Use `work` on groups of small files or `trial` for focused edits. Keep original lines stable. On `incomplete_draft`, fix the reported declarations together and resume.
- For a large clean checkout with a matching dependency cache, read [Compiler](compiler.md). Build the stable prerequisites once. Use only trusted projects, tactics and local caches.

## Choose one feedback loop

| Task | First action |
| --- | --- |
| A draft repeats a large amount of old code | Use [`compose`](paper.md) to build a separate checkout from shared source blocks, selected ranges and new declarations. Review the generated statements. |
| A fresh draft has a long chain of small modules | When module paths can change, [group related proofs](paper.md#group-short-files-in-a-new-draft) in a separate draft. Check the exported statements and update the coverage map. |
| Several existing proofs broke | Use `recover Root --cache "$CACHE" --out ../case`. In `../case/draft` run `port Root --cache "$CACHE" --plans ../attempts --fix --out ../pass1`. Review `recovery.json` for the original diagnostics. |
| Linked modules with open proofs | Run `port Root --cache "$CACHE" --out ../pass1 --split --checkpoint`. Use `brief ../pass1 --attempts` as soon as the first report arrives. |
| A few proofs on a live draft | Use `trial ../pass1 --edits edits.json --out ../fixes`. Read `brief ../fixes --attempts`. Pass `--plans ../fixes` to the next `port` for integration. |
| Many modules to prove, alone or with authorized writers | Call `work ../pass1 --worker alice --group 4 --limit 24 --facts 4 --compact --source --paper ../paper.json --wait 120`. Omit `--paper` without an index. Submit a module-to-edits object with `work ../pass1 --submit TICKET`. Repeat the packet options. Keep `--wait 120` during a live scan to avoid polling. Read the same assignment without `--compact` for full signatures. |
| One large module dominates the queue | Use [`work --share-file`](projects.md#share-a-large-file) with distinct authorized writers. Each ticket owns specific proof lines. Keep the draft unchanged and submit only the assigned lines. |
| Writers on one shared queue | At the first open proof in the live scan, start one `finish Root --cache "$CACHE" --follow ../pass1 --out ../checked` alongside the writers. It compiles finished branches while `port` and the writers work, then runs the final audit. |
| A long branch closed across several reports | Run `prebuild Root --cache "$CACHE" --report ../fixes --report ../pass1` while writing the rest. |
| All modules have complete reports | Export shared work once. Use `finish Root --cache "$CACHE" --report ../work --report ../pass1 --out ../checked` to build and audit directly. |
| A long proof fails after a revision | Inspect `attempt.body_line`, `references` and `subgoals`. Submit just the [changed lines](projects.md#make-the-smallest-mathematical-correction) with `work` or `trial`. Use literal replacements for repeated changes and `revise` to prepare plans offline. |
| Alternative drafts using already checked imports | Use `sweep` and `brief --tree`. Each draft gets the saved dependencies. |
| A reviewed map of new claims | Run `draft claims.json --outline steps.json` when the source has been mapped, or `draft claims.json` for a reviewed map alone. Read open goals, including provisional ones downstream of unsolved claims. |
| Several incomplete proofs | Use `solve Module --split`. Inspect `pending` and its indices into `facts`. Supply one `--plan` for the whole module. |
| A long proof | Write the main inference, induction or witnesses as a proof outline. Leave routine steps as `sorry` inside the plan. Use `--split` to fill them and `--fix` for failing tactics. |
| A change to a checked proof | Use `iterate Module --stdin`. To try alternatives without editing the file use `solve Module --local --plan plans.json --split`. |
| One known edit, changed definitions or new imports | Run `check Module`. Use `--axiom Full.name` for a specific dependency report. |
| Lean times out in `whnf` or `isDefEq` | [Profile the slow declaration](checking.md#locate-a-slow-elaboration-step) with `focus Module --profile-from START --through END`. Isolate the expensive application in a typed lemma. |
| Independent attempts on one draft | Send a `batch` or `combine` alternative files. Keep one owner for writes and builds. Respect delegation permissions. |

Read [Proof plans and examples](proofs.md) for exact commands. Keep the draft and axiom list stable across retries. Change only failed plan entries. When an obstruction repeats, isolate the missing implication or strengthen the induction hypothesis. [Checking and repair](checking.md) covers name lookup, goal inspection and timing.

## Finish

For a finished legacy project with plain `import Mathlib` entry files, preview `plan Root --trim` with the service running. Use [`finish Root --cache "$CACHE" --out ../checked --trim`](projects.md) to narrow imports in a separately checked copy. Review what clients can still import. Use the user's required verification command and output format.

For a large private build, `audit.py --replay Paper.Main --cache "$CACHE"` rechecks local proof terms in the upstream kernel. Report skipped declarations. Use [Delivery review](review.md) for the official build, axiom audit and comparison against the paper. Keep provisional and replay results separate from delivery. Apply edits only after full preflight. Report unresolved claims, changes to assumptions and wall time to acceptance. Separate authoring, proof checks and final verification. Count overlapping work once.

Stop the service with `python "$SKILL/scripts/lean_batch.py" stop` when you own it and the last client is finished.
