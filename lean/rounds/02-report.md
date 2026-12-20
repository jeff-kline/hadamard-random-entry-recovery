# Round 2 report (tier L1, plus Level items)

Branch `lean`. Lean is not installed locally; every check below is a CI run of the `lean` workflow. Final green run: 50435354114 (commit "Level law_exists: fintype instance convert").

## Status per target

| # | Target | Declaration | Helper file(s) | Status |
|---|--------|-------------|----------------|--------|
| 1a | Thm 1.1, model 2 | `recovery_bernoulli_of_local` | `L1/Sampling.lean`, `L1/Sampling2.lean` (`recovery_bernoulli_aux`) | proved |
| 1b | Thm 1.1, model 3 | `recovery_replacement_of_local` | `L1/Sampling.lean`, `L1/Sampling2.lean` (`recovery_replacement_aux`) | proved |
| 2a | Cor 1.7, upper bound | `completionProb_le` | `L1/Signs.lean` (`completionProb0_le`) | proved |
| 2b | Cor 1.7 | `random_signs_of_local` | `L1/Signs.lean` (`random_signs_aux`, `card_good_le`, `log_form`, `signs_arith`) | proved (all five conclusions) |
| 3 | Lemma 2.5 | `Level.fibres` | `Level/Proofs/Fibres.lean` | proved |
| 4 | Lemma 3.3 | `Level.law_exists` | `Level/Proofs/Minimax.lean` (generic game) plus instantiation in `Level/Statements.lean` | proved |
| 5 | Cor 1.6 (⇐) | `count_of_predict` | `L1/CountPredict.lean` | proved, taking `prediction_of_local` as the (still `sorry`) pinned lemma; `#print axioms` shows `sorryAx` only through it |

Not attempted (as instructed): `prediction_of_local`, `predict_of_count`, `entropy_experiment`, `one_level`, `anchors_fixed_law`, `rank_coord_ext`, `local_count`.
Final CI axiom report: targets 1a, 1b, 2a, 2b, 3 and 4 depend only on `propext, Classical.choice, Quot.sound`. No `sorry`, `admit`, `native_decide` or `axiom` in any new helper file. No statement or definition was changed; `Statements.lean`, `RandomSigns.lean` and `Level/Statements.lean` gained imports and replaced `sorry` bodies only.

## CI runs (14 budgeted; 11 consumed, counting the infrastructure failures and one rerun)

| Run id | Content | Duration | Outcome |
|--------|---------|----------|---------|
| 50429818209 | Sampling models 2 and 3 | 4m04s | success |
| 50430354317 | Cor 1.7 (Signs, RandomSigns) | 5m43s | infrastructure failure (`git` exit 128 in `lake exe cache get`); no Lean feedback |
| 50431060068 | + fibres, law_exists draft, retry | 3m43s | failed: two semicontinuity argument errors in Minimax (missing explicit set); Signs, Fibres, Sampling compiled |
| 50431491009 | Minimax fix | 4m51s | failed: law_exists body (rpow sign lemma, decidable instances, simp unfolding, unqualified `minimax_aux`); everything else compiled |
| 50432181353 | law_exists fixes + CountPredict | 5m (infra) | elan download SSL timeout, no Lean feedback |
| 50432181353 (rerun) | same | 5m24s | failed: nonexistent `mul_neg_of_neg_of_nonneg`, instance mismatches in minimax call, unresolved `sum_subtype` predicate; CountPredict, Fibres, Signs compiled |
| 50433438191 | law_exists fixes | 3m38s | failed: rpow identity, `Subtype` sum, final `Law.prob` unfolding |
| 50433892478 | law_exists fixes | 4m20s | failed: implicit predicate of `Finset.sum_subtype`, `ite` instance mismatch |
| 50434437029 | law_exists fixes | 3m32s | failed: implicit `Fintype` argument, residual `ite` goal |
| 50434811750 | law_exists fixes | 4m41s | failed: Fintype instance mismatch in `hsumP` (`Real.decidableLE` vs classical) |
| 50435354114 | `convert` for the instance | 3m39s | success; axioms as above |

The only declaration to fail several consecutive runs was `law_exists`, with a different error each time, all in the instantiation glue (not in the game theory); the stall rule was not triggered.

## Routes that differ from the paper

* Thm 1.1 models 2 and 3: same union bound over `Y` at distance `d ∈ [n, n²]` as `recovery_aux`, through a general fiberwise-sum lemma `exp_sum_bound` (factor `K`, used with `K = 1` and `K = (n²)^s`). Model 2: the weight of `{M ⊆ Ag(Y)}` is `(1-q)^d` by the binomial theorem (`Finset.sum_pow_mul_eq_add_pow`), then `1 - q ≤ e^{-q}`. Model 3: the draws with image in `Ag(Y)` number `(n²-d)^s` (`Fintype.card_piFinset_const`), and `((n²-d)/n²)^s ≤ e^{-qd}` (`ratio_pow_bound`). Model 3 uses `recovery_replacement_aux` for any `s` with `q n² ≤ s`.
* Cor 1.7: as in the paper's proof, except that the restriction map `restr M` is shown injective on the good set `G_M = {H : no other Hadamard Y agrees with H on M}` with image inside the unique patterns, so `|G_M| ≤ |U_M|`; the double count `Σ_M |G_M| = Σ_H (C(n²,s) - |badMasks H s|)` uses `recovery_aux`. The log form uses concavity of `log` (points 1 and 1/2, weights `1-2x`, `2x`) to get `-(2x log 2) ≤ log(1-x)` on `[0, 1/2]`. The helper file keeps copies `restr0`, `patterns0`, ... of the RandomSigns definitions (definitionally equal) because `RandomSigns.lean` cannot be imported by helpers.
* Lemma 2.5: a minimal coordinate set `I` such that vectors of `X` vanishing on `I` vanish gives `|I|` linearly independent vectors of `X` (so `|I| ≤ dim X`), and the projection onto `I` is injective on `F`; the box count is `(2b+1)^{|I|}`.
* Lemma 3.3 (route: **Sion**, `Sion.exists_isSaddlePointOn`, not a self-contained LP argument). `Level/Proofs/Minimax.lean` proves a generic statement for two finite index types: if every `ν` in the simplex on `ι` has a column `j` with `β < Σ_i [B i j] ν_i`, then some `μ` on `κ` has `β < Σ_j [B i j] μ_j` for every `i`. The payoff is bilinear on two standard simplices (continuous, quasiconvex and quasiconcave via `LinearMap.convexOn`/`concaveOn`). The instantiation builds a `TypeDist` from `ν` (support = image of the subtype), uses `Θ ≥ Θ₃` (needs `Hk ≥ 0` and `a^{-1/3} ≥ 0`) and strictness `Σ ν rate > Θ`, and builds the `Law` by extending `μ` by zero off the permitted sets. The case `a < 0` is handled separately (then `β = (a³)⁻¹ < 0` and the point mass at `∅` works); in the paper `a ≥ a₀ ≥ 3` so this case is vacuous there, but the pinned statement has no such hypothesis.
* Cor 1.6 (⇐): the inequality of `prediction_of_local` is divided by `N_n`; `log(n²+1) ≤ 3 log n` and `(log n)² ≤ 4n` give `log(n²+1)/N_n ≤ 12/n`; the `e_b` term is bounded by `|C||e_b|` using `0 ≤ (n²-b)/n² ≤ 1`, so no sign of `e_b` is needed. A squeeze along `atTop ⊓ 𝓟 S` finishes.

## Quantifier order in `law_exists`

The statement is `∃ μ : Law m, (supported on permitted J) ∧ ∀ τ, Θ < τ.rate → β < μ.prob (¬ Good)`. The proof produces `μ` before any `τ` or realization is considered, from the pinned hypothesis on all `ν : TypeDist`. The law depends only on `P, S, C, k, C₃`.

## Statements believed false or vacuous

None found. Observations:

* `random_signs_of_local` and `completionProb_le` need `s ≤ n²`; it is derived from `q ≤ 1`, so `hq1` is used there (it was unused in round 1).
* `law_exists` holds for `a < 0` for the trivial reason above; this is harmless for Proposition 3.1.
* `count_of_predict` is conditional on `prediction_of_local`, which is still `sorry`.

## Notes for the next round

* CI setup cost (~3.5 minutes) dominates; two of 11 runs were lost to GitHub-side network failures (cache fetch, elan download).
* `Finset.sum_subtype` has an implicit `Fintype (Subtype p)` argument; with `Real` inequalities the inferred `DecidablePred` differs from the classical one, so `convert` is needed to compare sums over `Subtype`.
* `dif_pos`/`dif_neg`, `push_neg` and `stdSimplex` lemmas (`convex_stdSimplex`, `isCompact_stdSimplex`, `single_mem_stdSimplex`) are deprecated in this Mathlib (warnings only).
