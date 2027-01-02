# Delivery review

Run from the project root with a trusted checkout. For each advertised public result record a claim and run `python "$SKILL/scripts/audit.py" claims.json`. For a build and axiom report alone use `python "$SKILL/scripts/lean_batch.py" verify Paper.Main --axiom Paper.main`. This command looks up names in the combined legacy import. Omitting `--axiom` only checks the build.

## What a claim audit checks

Use `audit.py claims.json --preflight` during development with a running service. It compares current drafts to the recorded types and checks their axiom dependencies. Finish with `audit.py claims.json` or the matching `--cache` build. Both paths disable automatic implicit parameters in expected types.

1. The map references an existing source document and contains a valid graph.
2. Lake builds the selected module targets together with warnings treated as failures.
3. A separate Lean invocation imports each advertised module, grouping its claims. For a modern module, the audit uses `module` and `public import` to check what a downstream modern client can see. A legacy module gets an ordinary import. For each row Lean checks `example : expectedType := @fully.qualified.name`. It may accept definitionally equal types.
4. Each mapped declaration must produce its own `#print axioms` result. Dependencies outside `propext`, `Classical.choice` and `Quot.sound` fail the default policy. In particular, a proof depending on `sorryAx` fails.

With [independent definitions](formalization.md#capture-the-intended-statement), pass `--definitions defs.json` to both the draft and final checks. A separate ordinary import of the selected modules lets Lean see definition bodies, including those in modern modules. For each recorded name it checks `example : (@name) = (expectedTerm) := rfl` and its axioms. This is a definitional equality check. Equivalent formulas with different definitions may need a separate proof. The per-module checks still test public access to the mapped claims.

## What a project check covers

In a clean supported project, [the private build workflow](compiler.md) accepts `--cache "$CACHE"` with a trusted matching cache. Keep the result labels in reports.

| Scope | Evidence |
| --- | --- |
| `requirements_preflight` | Draft types and supplied definitions checked on one revision. Review premise paths, unmatched claims and the source. |
| `claim_preflight` | Selected declarations match the stated types in a combined environment. Check the exported module and the statement against the paper separately. |
| `incomplete_draft` | Some modules failed to elaborate and their consumers are deferred. Review `declaration_errors`. |
| `provisional_proofs` or `provisional_trial` | Drafts may consume other unproved statements. Integrate the plans first. |
| `official_ready` | The upstream compiler checked finished branches. Inspect `deferred` and run the final audit after integration. |
| `upstream_kernel_replay` | `audit.py --replay Paper.Main --cache "$CACHE"` checks safe local terms and their axiom dependencies using the upstream kernel. Report `skipped` alongside the checked count. |
| `official_project_axioms` | `audit.py --all Paper.Main --cache "$CACHE"` obtains an upstream build and checks theorem and axiom entries throughout the imported project. |
| Accepted claim map | The declared results inhabit the reviewed types and pass the specified axiom policy. The `--cache` path obtains upstream artifacts through the private graph. The ordinary command uses Lake. |

For a paper, compare the claim map to the manuscript even if every build, replay and axiom check succeeds.

## What the reviewer checks

- Reconcile every in-scope theorem, auxiliary claim and corollary with the source. Explain omissions, changed definitions, altered assumptions and the scope of any partial result.
- Read the definitions used in the expected type. Confirm parameter domains, quantifiers and implicit assumptions. The map is human-authored input. Its accuracy and completeness require review.
- Check tracked sources for placeholders, extra axioms, disabled checks and unfinished branches. Review hits in context. An axiom audit covers the dependencies of the named declarations only.
- Review the actual exported signatures and run the repository's standard build or tests when their scope extends beyond the selected modules. For a public release, reproduce the checks in a fresh checkout with the pinned dependencies.
- Report the source revision, verified targets, commands, unresolved issues and any failures. Preserve stable artifacts, remove scratch files created during exploration, and leave unrelated work intact.

A useful progress update names the strongest verified claim and the exact missing bridge. For example, “The finite case builds. The general theorem still assumes the limit exchange. The remaining task is to prove that interchange under the paper's boundedness hypothesis.”
