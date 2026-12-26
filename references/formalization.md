# From paper to declarations

## Read from the target backward

Keep the paper's argument next to the Lean goal. [Index it locally](paper.md) and pass `--paper` to `draft`, `work` or `brief`. Turn each “therefore” into the exact lemma, witness, bound or induction step it needs. For a revision, inspect the changed text and its dependants before rewriting a proof.

Record the source revision and scope. Use theorem numbers, section titles or page references that another reader can locate. For a PDF, check symbols against the page when text extraction loses negations, indices or quantifier order. For LaTeX, expand local macros and follow the referenced definitions.

Build a small table of objects, domains, assumptions and dependencies. Check whether each parameter is fixed before a choice is made. A uniform bound and a pointwise bound use different quantifier orders. For example, `∀ ε > 0, ∃ N, ∀ x, …` requires one index for all x. Moving `∀ x` ahead of `∃ N` permits the index to depend on x.

Check for other changes that can make an easier statement look complete.

- An extra typeclass can impose finiteness, nonemptiness, decidability or regularity.
- A redefined object can build the desired property into its constructor.
- A universal quantifier over an empty type can make the result vacuous.
- An undeclared type name can become an implicit parameter. Use `set_option autoImplicit false` for new declarations when the project permits it. Inspect all binders in `#check @name`.
- A helper premise can silently contain the entire theorem. List where that premise is discharged.
- Distinguish a result for a restricted family from its generalization. Record a separate bridge lemma when converting representations.

For extensions, divide the old proof into unchanged results, results that need a conversion lemma and genuinely new arguments. Make one example type-check through the conversion before porting a long chain.

If most of the project is new, write the statements of the key lemmas and the final argument together. Let the final argument use those exact signatures. Catch missing premises and wrong quantifiers while changing the statements is cheap. In a separate draft, provisional proofs let Lean check the structure of downstream arguments. Use [Project workflow](projects.md) to track which proofs still depend on them. Group adjacent lemmas with the same context, then give independently changing arguments separate modules. Avoid a long chain of one-theorem files.

## Capture the intended statement

Use [the example](../examples/claims.json) as a template. `paper` is relative to the JSON file. Each entry has a unique source `id`, the `module` exporting the result, a fully qualified `declaration`, its intended Lean `type` on one line and a list of prerequisite IDs in `depends`. Write types in the context available after just importing that module. Use qualified names and explicit binders. Record separate named declarations for distinct mapped results.

`python "$SKILL/scripts/audit.py" claims.json --plan` checks the graph, including missing prerequisites and cycles. These edges describe the proposed mathematical route. The tool does not infer them from proof terms.

Prefer expected types written from the paper before completing the proofs. A type copied straight from the final theorem will also copy any accidental weakening. Keep an explanation of ambiguous conventions alongside the map. Ask the user about a material unresolved ambiguity when the source and project do not settle it.

## Find the main obstacle early

Put several `#check` queries below the same imports in one in-memory draft. For instance, in a running service use `python "$SKILL/scripts/lean_batch.py" check Paper.Main --stdin --json < probe.lean`, or pipe the same source from memory. Each request includes the whole file. Use an existing module path, and keep exploratory commands out of the saved source.

Search local definitions and the project's version of Mathlib. Use `#check` to inspect candidate signatures and `#print` to inspect definitions. Try a small instance of the key inference. If the intended argument fails, write down the exact missing implication and either prove it, find a counterexample or report the gap.

When proving by induction, identify what decreases, which parameters change, and what the next invocation needs. Generalize the changing parameters before induction. Test the terminal step and one transition against the same interface. Keep independent helper lemmas near their consumers until multiple modules need them.
