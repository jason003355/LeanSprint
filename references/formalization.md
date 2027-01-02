# From paper to declarations

## Read from the target backward

Keep the paper's argument next to the Lean goal. [Index it locally](paper.md) and pass `--paper` to `draft`, `work` or `brief`. Turn each “therefore” into the exact lemma, witness, bound or induction step it needs. For a revision, inspect the changed text and its dependants before rewriting a proof.

Record the source revision and scope. For a PDF, inspect `paper FILE.pdf` and compare key formulas with the page images. For LaTeX, expand local macros and follow the referenced definitions. Read figures, appendices and unnumbered arguments that support the requested results.

Use the user's requirements as the coverage list. For each item record its location, quantifier order, assumptions, intended conclusion, exported Lean declaration and remaining gap. Reuse an existing coverage format. A single public theorem can support several criteria when its proof covers each one. The optional typed claim map below uses one row per distinct declaration. Check the names and scope again after moving or renaming files.

Build a small table of objects, domains, assumptions and dependencies. Check whether each parameter is fixed before a choice is made. A uniform bound and a pointwise bound use different quantifier orders. For example, `∀ ε > 0, ∃ N, ∀ x, …` requires one index for all x. Moving `∀ x` ahead of `∃ N` permits the index to depend on x.

Check for other changes that can make an easier statement look complete.

- An extra typeclass can impose finiteness, nonemptiness, decidability or regularity.
- A redefined object can build the desired property into its constructor.
- A universal quantifier over an empty type can make the result vacuous.
- An undeclared type name can become an implicit parameter. Use `set_option autoImplicit false` for new declarations when the project permits it. Inspect all binders in `#check @name`.
- A helper premise can silently contain the entire theorem. List where that premise is discharged.
- Distinguish a result for a restricted family from its generalization. Record a separate bridge lemma when converting representations.
- For an algorithm, state what each iteration computes and prove that the implemented steps realize it. Derive time or operation bounds from those steps, including initialization and the stopping rule. Prove any count used as an upper bound.
- Test boundary cases such as zero mass, ties, singular inputs, empty sets and endpoints when they belong to the domain. For an error in the original text, give the precise correction and its proof or counterexample.

For extensions, divide the old proof into unchanged results, results that need a conversion lemma and genuinely new arguments. Make one example type-check through the conversion before porting a long chain.

If most of the project is new, write the statements of the key lemmas and the final argument together. Let the final argument use those exact signatures. Catch missing premises and wrong quantifiers while changing the statements is cheap. In a separate draft, provisional proofs let Lean check the structure of downstream arguments. Use [Project workflow](projects.md) to track which proofs still depend on them. Group adjacent lemmas with the same context, then give independently changing arguments separate modules. Avoid a long chain of one-theorem files.

For a fresh project, estimate the final build while choosing its structure. Every file pays to load its transitive imports in a clean build. A short common model, a file for the main bound, and separate independent applications let the applications build together. Import the model directly when an application only uses its definitions. Keep shared notation and variables local to their sections. If the draft has grown into many small files, [group related proofs](paper.md#group-short-files-in-a-new-draft) before the final build when the task allows it. Preserve public module paths that clients already depend on.

Before launching a background build, check that its module paths, import headers and shared definitions are stable. If you are about to combine files or replace a broad import, do that first. A background build of the old layout can still hold up submission. For a question about visibility or private helpers, compile the smallest affected import and its consumer.

Check the full root once local proofs converge. Budget for an independent build in the required environment, even after a fast combined preflight. If an external judge always performs a fresh build, a second identical build immediately beforehand will not warm that judge's local outputs.

## Capture the intended statement

Use [the example](../examples/claims.json) as a template. `paper` is relative to the JSON file. Each entry has a unique source `id`, the `module` exporting the result, a fully qualified `declaration`, its intended Lean `type` on one line and a list of prerequisite IDs in `depends`. Write types in the context available after just importing that module. Use qualified names and explicit binders. Record separate named declarations for distinct mapped results.

`python "$SKILL/scripts/audit.py" claims.json --plan` checks the graph, including missing prerequisites and cycles. These edges describe the proposed mathematical route. The tool does not infer them from proof terms.

Write the central expected type from the paper first. A type copied straight from the final theorem will also copy any accidental weakening. Keep an explanation of ambiguous conventions alongside the map. Ask the user about a material unresolved ambiguity when the source and project do not settle it.

Pin the definitions that determine the meaning of the main result as well. For example, if eligibility requires a positive natural number, put the following in `defs.json`.

```json
{"Rules.Eligible": "fun n : Nat => 1 ≤ n"}
```

Write each right-hand side from the source in one line, spelling out parameters and qualifying names. Referring back to the same definition would make the check vacuous. Pin any other definitions that the terms rely on. Use only trusted maps. Lean elaborates their contents.

```sh
python "$SKILL/scripts/audit.py" claims.json --requirements --definitions defs.json
python "$SKILL/scripts/audit.py" claims.json --definitions defs.json
```

The first command needs the running service. It compares signatures, reports definition checks separately and lists [inputs by binder and field](checking.md). Use `unmatched_planned_users` to find affected claims in your plan. A different valid proof can bypass a planned lemma. The second command checks compiled exports and the same core definitions. Run it after the last edit. Add `--cache PATH` only to the second command when using a matching dependency checkout.

With the project service running, check a selected target while the other branches are still open.

```sh
python "$SKILL/scripts/audit.py" claims.json --preflight "Theorem 2"
```

Give one or more exact IDs after `--preflight`, or omit the IDs to check the entire map. The full graph must be well formed. Only the selected statements and their imported sources are checked. The preflight uses one combined environment. Run the separate [official audit](review.md) to check exports.

For example, if the paper requires `∀ d, Result d` and Lean reports `∀ d, Certificate d → Result d`, the remaining proof needs a construction of `Certificate d` from the paper's assumptions. Keep the original target in the map. Write the outer proof that consumes this construction and address the missing step before adding results that depend on the same certificate. If the construction stays open, report which conclusions remain conditional.

## Find the main obstacle early

In a running service, [look up](checking.md#find-imported-declarations) several plausible names together. Use the reported defining modules to choose imports before writing a long chain. Check actual terms, notation, local instances and `#check @name` in the intended environment with `python "$SKILL/scripts/lean_batch.py" check Paper.Main --stdin --suggest --json < probe.lean`, or pipe the same source from memory. Each request includes the whole file. Keep exploratory commands out of the saved source.

Search local definitions and the project's version of Mathlib. Use `#check` to inspect candidate signatures and `#print` to inspect definitions. Try a small instance of the key inference. If the intended argument fails, write down the exact missing implication and either prove it, find a counterexample or report the gap.

When proving by induction, identify what decreases, which parameters change, and what the next invocation needs. Generalize the changing parameters before induction. Test the terminal step and one transition against the same interface. Keep independent helper lemmas near their consumers until multiple modules need them.
