# LeanSprint

**Help your AI agent write, compile, and check Lean 4 code faster.**

[Download v0.3.0](https://github.com/jason003355/LeanSprint/releases/download/v0.3.0/LeanSprint-0.3.0.zip) · [Try the demo](examples/revision) · [Compiler setup](references/compiler.md) · [Benchmarks](BENCHMARKS.md) · [74 task runs](#latest-task-runs) · [Apache 2.0](LICENSE)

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

## Latest task runs

[AutoformBench](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6) · Windows · Lean 4.36.0 · GPT-6.3 Astra (xhigh) · 30-minute limit

Each row shows the latest recorded run for that task. Times (mm:ss) include proof writing, compilation and final verification. LeanSprint 0.4.2 was a local build. The download above is v0.3.0.

| # | Task | Start (UTC) | LeanSprint 0.4.2 | lean4-skills 4.12.0 |
|---:|---|---|---:|---:|
| 1 | [Cherednik algebras · Thm. 8.6](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_8_6) | 2026-12-31 11:03 | Timeout | Unfinished |
| 2 | [Low-rank models · Convex optimality](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/low_rank_convex_globalOptimality_from_fullEqConvexCertificate) | 2026-12-31 11:33 | 08:28 | 10:57 |
| 3 | [Submodular functions · Prop. 8.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_8_1) | 2026-12-31 11:46 | 08:54 | 12:59 |
| 4 | [Lie theory · Thm. 20.10](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_20_10) | 2026-12-31 12:02 | 14:12 | 24:56 |
| 5 | [Matrix concentration · Matrix Chernoff](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/matrix_conc_matrix_chernoff_statement) | 2026-12-31 12:28 | 17:16 | 22:09 |
| 6 | [Sparse optimization · Lemma 3.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_lemma_3_3) | 2026-12-31 12:58 | 07:47 | 11:54 |
| 7 | [Cherednik algebras · Prop. 2.18](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_proposition_2_18_delta_conjugates_bar_hamiltonian) | 2027-01-01 11:26 | 12:24 | 16:01 |
| 8 | [Low-rank models · Lemma 2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/low_rank_lemma2_nuclearNorm_eq_sInf_factorizationPenalties) | 2026-12-31 13:40 | 06:55 | 10:26 |
| 9 | [Submodular functions · Prop. 5.4](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_5_4_lq_relaxation) | 2026-12-31 13:51 | 10:25 | 14:39 |
| 10 | [Lie theory · Levi decomposition](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_levi_decomposition_splitting) | 2026-12-31 14:06 | 14:07 | 17:02 |
| 11 | [Matrix concentration · Thm. 7.7.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/matrix_conc_theorem_7_7_1_intrinsic_matrix_bernstein_hermitian) | 2026-12-31 15:49 | 19:40 | 22:45 |
| 12 | [Sparse optimization · Prop. 5.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_5_1) | 2026-12-31 16:19 | 05:41 | 08:40 |
| 13 | [Cherednik algebras · Thm. 6.5](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_6_5_exists_large_truncated_regular_bound) | 2026-12-31 15:25 | 18:18 | 19:04 |
| 14 | [Low-rank models · Problem 3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/low_rank_problem3_softThresholdedSVD_solution) | 2026-12-31 16:29 | 07:35 | 10:54 |
| 15 | [Submodular functions · Prop. 5.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_5_1_convex_relaxation_of_supports) | 2026-12-31 16:40 | 07:12 | 09:27 |
| 16 | [Lie theory · Thm. 10.4](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_10_4_frobenius) | 2027-01-01 21:07 | 23:22 | 27:25 |
| 17 | [Matrix concentration · Thm. 3.6.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/matrix_conc_thm_3_6_1_master_bounds) | 2027-01-01 21:35 | 13:50 | 17:19 |
| 18 | [Sparse optimization · Prop. 1.8](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_1_8) | 2026-12-31 17:51 | 05:47 | 09:48 |
| 19 | [Cherednik algebras · Prop. 3.16](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_proposition_3_16_generalized_weight_spaces_are_submodules) | 2026-12-31 18:01 | 07:27 | 08:41 |
| 20 | [Low-rank models · Eq. 25](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/low_rank_equation25_globalOptimality_from_fullEquation26Certificate) | 2026-12-31 18:10 | 06:10 | 08:17 |
| 21 | [Submodular functions · Prop. 10.5](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_10_5) | 2027-01-01 12:43 | 07:30 | 10:38 |
| 22 | [Lie theory · Prop. 22.15](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_22_15) | 2027-01-01 12:54 | 09:57 | 13:01 |
| 23 | [Sparse optimization · Prop. 1.2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_1_2) | 2026-12-31 18:59 | 07:03 | 08:42 |
| 24 | [Cherednik algebras · Prop. 4.12](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_proposition_4_12_macdonaldMehta_G_entire) | 2027-01-01 22:02 | 17:29 | 20:30 |
| 25 | [Low-rank models · Thm. 2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/low_rank_theorem2_qpca_no_local_nonglobal_minima) | 2027-01-01 13:38 | 13:59 | 17:20 |
| 26 | [Submodular functions · Prop. 8.6](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_8_6) | 2026-12-31 20:06 | 08:38 | 11:15 |
| 27 | [Lie theory · Thm. 18.9](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_18_9) | 2026-12-31 20:18 | 07:46 | 11:47 |
| 28 | [Sparse optimization · Prop. 1.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_1_3) | 2026-12-31 20:30 | 05:00 | 07:09 |
| 29 | [Cherednik algebras · Thm. 2.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_2_1_rational_quantum_calogero_moser) | 2027-01-01 22:23 | 17:41 | 28:50 |
| 30 | [Submodular functions · Prop. 10.4](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_10_4) | 2026-12-31 21:07 | 05:48 | 09:51 |
| 31 | [Lie theory · Thm. 9.11](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_9_11_bijective) | 2026-12-31 21:18 | Unfinished | Timeout |
| 32 | [Sparse optimization · Prop. 1.6](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_1_6) | 2026-12-31 21:48 | 05:37 | 08:37 |
| 33 | [Cherednik algebras · Thm. 2.15](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_2_15_dunkl_operators_commute) | 2026-12-31 21:57 | 10:18 | 11:27 |
| 34 | [Submodular functions · Prop. 10.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_10_3) | 2026-12-31 22:09 | 05:14 | 07:11 |
| 35 | [Lie theory · Thm. 8.8](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_8_8_lieHom_exists_agrees_derivative) | 2026-12-31 22:16 | 05:24 | 07:04 |
| 36 | [Sparse optimization · Prop. 1.9](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_proposition_1_9) | 2027-01-01 14:24 | 14:49 | 16:35 |
| 37 | [Cherednik algebras · Prop. 4.26](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_proposition_4_26_support_of_xi_denominator_form) | 2027-01-01 14:43 | Unfinished | Timeout |
| 38 | [Submodular functions · Prop. B.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_B_3) | 2026-12-31 23:15 | 06:03 | 10:52 |
| 39 | [Lie theory · Thm. 7.5](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_7_5) | 2027-01-02 04:00 | 22:46 | 23:17 |
| 40 | [Sparse optimization · Lemma 3.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/sparsity_lemma_3_1) | 2026-12-31 23:56 | 05:21 | 07:50 |
| 41 | [Cherednik algebras · Thm. 3.46](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_3_46_serre_homogeneous_finite_module_free) | 2027-01-02 06:23 | 15:44 | 17:17 |
| 42 | [Submodular functions · Prop. 5.2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_5_2) | 2027-01-01 00:17 | 05:40 | 09:41 |
| 43 | [Lie theory · Thm. 25.17](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_25_17) | 2027-01-01 15:44 | 29:23 | 22:35 |
| 44 | [Cherednik algebras · Prop. 8.21](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_proposition_8_21) | 2027-01-01 00:57 | 15:12 | 17:43 |
| 45 | [Submodular functions · Prop. 5.6](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_5_6) | 2027-01-01 01:18 | 06:10 | 08:14 |
| 46 | [Lie theory · Dynkin graph realization](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_listed_dynkinGraph_is_realized) | 2027-01-01 16:14 | Timeout | Timeout |
| 47 | [Cherednik algebras · Thm. 7.26(i)](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_7_26_i) | 2027-01-01 16:45 | 15:18 | 21:47 |
| 48 | [Submodular functions · Prop. 11.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_11_1) | 2027-01-01 02:25 | 04:40 | 09:40 |
| 49 | [Lie theory · Third fundamental theorem](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_third_fundamental_theorem_of_lie_theory) | 2027-01-01 02:35 | Unfinished | Timeout |
| 50 | [Cherednik algebras · Thm. 4.17](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_4_17_support_is_union_of_stabilizer_strata) | 2027-01-01 03:06 | 08:22 | 12:11 |
| 51 | [Submodular functions · Prop. 8.5](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proposition_8_5_decomposition_of_dualityGap) | 2027-01-01 03:19 | 06:23 | 09:47 |
| 52 | [Lie theory · Prop. 5.10(ii)](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_5_10_ii) | 2027-01-01 03:29 | 05:46 | 07:32 |
| 53 | [Cherednik algebras · Thm. 3.20](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_3_20_grading_element_local_finiteness) | 2027-01-01 03:37 | 11:43 | 12:12 |
| 54 | [Submodular functions · Proximal problem](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_proximalProblem_from_submodularFunctionMinimizations) | 2027-01-01 03:55 | 07:29 | 09:22 |
| 55 | [Lie theory · Thm. 4.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_4_1) | 2027-01-01 04:04 | 15:35 | 17:35 |
| 56 | [Cherednik algebras · Thm. 8.14](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_8_14) | 2027-01-01 04:28 | Unfinished | Unfinished |
| 57 | [Submodular functions · Prop. 5.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_prop_5_3_stable_sparsity_patterns) | 2027-01-01 04:58 | 10:34 | 13:24 |
| 58 | [Lie theory · Lemma 15.18](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_lemma_15_18) | 2027-01-01 05:13 | 06:29 | 08:37 |
| 59 | [Cherednik algebras · Thm. 3.43](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/double_hecke_theorem_3_43_irreducible_iff_frobenius) | 2027-01-02 04:25 | 21:20 | 26:10 |
| 60 | [Submodular functions · Prop. 5.5](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/submodular_prop_5_5_variational_formulation) | 2027-01-01 06:01 | 13:36 | 17:13 |
| 61 | [Lie theory · Cartan’s criterion for solvability](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_cartanCriterionSolvability) | 2027-01-01 17:40 | 06:17 | 09:50 |
| 62 | [Lie theory · Thm. 23.7(ii)](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem23_7_ii) | 2027-01-01 06:32 | 20:30 | 21:27 |
| 63 | [Lie theory · Prop. 19.3](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_19_3) | 2027-01-01 06:58 | 06:18 | 09:41 |
| 64 | [Lie theory · Thm. 3.13](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_3_13_closed_subgroup_is_closed_lie_subgroup) | 2027-01-02 05:25 | 24:47 | 27:51 |
| 65 | [Lie theory · Prop. 6.7](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_6_7_abstract) | 2027-01-01 07:38 | 05:57 | 09:05 |
| 66 | [Lie theory · Thm. 13.1](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_13_1_poincare_birkhoff_witt) | 2027-01-01 07:48 | 19:09 | 20:26 |
| 67 | [Lie theory · Thm. 26.4](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_26_4_weyl_character_formula) | 2027-01-01 18:24 | Unfinished | Timeout |
| 68 | [Lie theory · Thm. 21.10](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem_21_10) | 2027-01-01 18:54 | 29:19 | 25:33 |
| 69 | [Lie theory · Prop. 26.8](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_26_8) | 2027-01-01 19:24 | Timeout | Timeout |
| 70 | [Lie theory · Thm. 14.6](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_theorem14_6) | 2027-01-02 00:28 | 29:17 | Timeout |
| 71 | [Lie theory · Prop. 17.2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_17_2) | 2027-01-01 10:15 | 05:55 | 09:58 |
| 72 | [Lie theory · Prop. 2.2](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_2_2) | 2027-01-02 02:45 | 08:26 | 11:17 |
| 73 | [Lie theory · Prop. 1.18](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_1_18) | 2027-01-01 20:49 | 12:29 | 14:54 |
| 74 | [Lie theory · Prop. 12.4](https://github.com/facebookresearch/autoformbench/tree/af1aa38fd44e019e566bce0b5a168609a886d8e6/workspaces/lie_proposition_12_4) | 2027-01-01 11:16 | 05:08 | 08:18 |

**Summary** · 74 tasks across six subjects. Both tools finished 65 tasks within the time limit. On one task only LeanSprint finished, and on eight tasks neither tool finished.

## License and citation

LeanSprint v0.3.0 is open source under the [Apache License 2.0](LICENSE). You may use, modify and redistribute it under those terms. See [NOTICE](NOTICE) for attribution, the [Lean 4 notices](scripts/kernel/NOTICE) and the [earlier MIT grant](licenses/LeanSprint-v0.1.0-MIT.txt).

Created by [Zihang Yin](https://github.com/jason003355). [Cite LeanSprint](CITATION.cff).
