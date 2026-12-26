# Proof plans and examples

Run the commands from a trusted project with the [service](engine.md) running. Keep one session across batches of proof attempts. The worker checks the selected theorems against their original types. Isolated attempts use the environment immediately before each theorem.

## Fill a file in one round

For example, suppose `Demo/Main.lean` has these three lines.

```lean
theorem swap' (p q : Prop) (h : p) (k : q) : q ∧ p := by sorry
theorem beta (n : Nat) : n + 0 = n := by
  sorry
```

```sh
python "$SKILL/scripts/lean_batch.py" solve Demo.Main --split --axiom beta
```

`pending` lists open goals in the original file. Follow each goal's zero-based `facts` indices into the reply's deduplicated table of signatures and short definitions. Check `refinement` for a possible split. Suggestions can be irrelevant. A refinement with open goals is only a proposed next step.

Give Lean the part that needs mathematical judgment. A plan maps **one original proof line** per theorem to a complete term or a list in preference order. Include `by` for tactic proofs. Use a line containing the proof body, including the line with `sorry` in a multiline proof. Each ordinary target must have an empty body such as `by sorry`. Use one-based line numbers and Unicode character columns.

```json
{
  "1": ["by\n  constructor\n  · sorry\n  · sorry", "⟨k, h⟩"],
  "3": "by\n  have e : n + 0 = n := by sorry\n  exact e"
}
```

```sh
python "$SKILL/scripts/lean_batch.py" solve Demo.Main --plan plans.json --split --axiom beta --write
```

With `--split` the worker tries nested holes in each proposed outline in isolation. `--fix` also covers supported single-line tactics at Lean error locations. Review `outlines` for individual branches and `rejected` for whole-body failures. An unfinished outline can return a `draft` with the successful steps filled. Its pending lines are relative to the outline. Keep its indentation when continuing. The integrated result still has to elaborate, including linters and any requested axiom checks.

- For a specific step, use `--at 42 "exact h"` or `--at 42:5 "simpa using h"`. This targets original file positions. `--tactic` supplies general suggestions. `--only` selects explicit tactics without guided splitting.
- A single `solve` visits 64 open positions by default. Raise `--limit` for a larger scan and check `skipped`. Project commands (`port`, `trial` and `sweep`) cover all positions in a module, checking large plans in batches in the same Lean environment. `--budget` limits Lean heartbeats per trial. It does not bound the whole command.
- Keep the same draft while adjusting the plan. Unchanged proof alternatives, outlines and goal trials can be reused while that snapshot remains in the worker. Keep the same axiom list and imports. A missed cache entry only costs time.
- `--write` applies the complete solution to a matching local saved file. Check `ok`, `scope=full_preflight`, `remaining=0` and `written`. On an incomplete result the original file stays intact. Use `--stdin` for an in-memory draft without writes.

## Revise a paper

For multiple linked modules, use [Project workflow](projects.md). It supports a live list of open goals, small text changes to rejected proofs, separate agent plans and restart checkpoints. For a single file use the following command.

```sh
python "$SKILL/scripts/lean_batch.py" solve Paper.Main --from ../old/Proofs --split --plan plans.json --axiom Paper.main
```

The old tree is a trusted source of proof terms. LeanSprint indexes conventional unindented `theorem` and `lemma` declarations. It suggests candidates by name and statement, including simple binder renamings. New definitions, ambient section variables and changed hypotheses can invalidate an old proof even when the printed statement looks identical. Lean checks each proposal in the new environment. The plan takes priority over old proofs. Remaining goals go through ordinary proof search.

For eight or more fresh proposals that cover the file, `solve` can check all first choices in one pass. Each first choice must come from an explicit plan or a matching old name and signature. Lean compares the parser ranges, every byte outside the selected bodies, and the original theorem names, universe parameters and types. `jointly_checked` counts proofs verified together. A group result is valid only for that assembled file. If it fails, individual trials recover successful proofs and report the remaining errors. `--fix` uses individual trials directly.

If a family fails for the same new assumption, prove the conversion once. Supply that lemma to the affected proofs. Recheck its exported type before distributing the work.

## Edit a checked file

```sh
python "$SKILL/scripts/lean_batch.py" check Paper.Long
python "$SKILL/scripts/lean_batch.py" solve Paper.Long --local --plan plans.json --split --axiom Paper.main
python "$SKILL/scripts/lean_batch.py" iterate Paper.Long --stdin --axiom Paper.main < edited.lean
```

- `--local --plan` selects existing proof bodies in the exact checked version. It can test many whole-body alternatives without sending a rewritten file. The returned edits are read-only proposals.
- `--local --stdin` without a plan searches holes in already changed proof bodies. The surrounding bytes must match a successful snapshot. Use `--at` in the changed source. A new theorem or definition needs an ordinary check.
- `iterate` takes an edited file. An eligible proof edit yields `edited_proofs`. With `--axiom` the kernel replays the requested dependency closure and edits, yielding `kernel_dependencies`. `--replay` asks for the whole remaining suffix. Unsupported changes may need `full_preflight`. Read the returned scope. A partial check never substitutes for building the saved files.
- Use `prepare Paper.Long --proofs` after a successful check to save a restart checkpoint on Windows. It costs disk space and preparation time. Reserve it for modules you will revisit. The service checks dependencies on restore.

## Work on a claim map

Use [the trade example](../examples/trade/paper.md) in a clean copy of `examples/trade`. Review the [claim types](../examples/trade/claims.json) first.

```sh
python "$SKILL/scripts/lean_batch.py" start
python "$SKILL/scripts/lean_batch.py" draft claims.json --write
python "$SKILL/scripts/audit.py" claims.json
python "$SKILL/scripts/lean_batch.py" stop
```

`draft` groups claims into modules and sends the ready groups together. Use `--import Paper.Foundations` to supply existing definitions. Newly generated claims use closed Lean propositions. `--plan` maps **claim IDs** to proof terms or outlines here. `--hint "Participation" "intros; omega"` supplies a targeted tactic. `--from` provides trusted prior proofs.

`proposed` includes work completed on top of provisional dependencies. Resolve `blocked_by` first. Only a completely successful preflight may create new files. Draft generation rejects any existing destination. Verify each module's imports separately with the official audit.

## Coordinate independent attempts

With permission to delegate, give each agent distinct claim IDs or proof ranges. Let one owner integrate edits. For competing solutions, keep imports and statements identical.

```sh
python "$SKILL/scripts/lean_batch.py" combine Paper.Main --candidate a.lean --candidate b.lean --axiom Paper.main
python "$SKILL/scripts/lean_batch.py" batch < jobs.json
```

`combine` checks alternatives in file order per theorem and runs a complete check of the composition. `batch` accepts up to 64 read-only requests as one JSON array. A client can keep `connect` open for repeated newline-delimited requests.

```json
[
  {"op":"solve","modules":["Paper.Main"],"split":true},
  {"op":"check","modules":["Paper.Bounds"],"axioms":["Paper.bound"]}
]
```
