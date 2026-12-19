# Round 3 report (tier L1: prediction and counting-is-prediction)

Branch `lean`. Lean is not installed locally; every check is a CI run of the `lean` workflow. Final green run: 50449318393 (commit "PredictCount fixes"), 6 of 14 runs used.

## Status per target

| # | Target | Declaration | Helper file(s) | Status |
|---|--------|-------------|----------------|--------|
| 1 | Cor 1.5 (prediction), conditional on Thm 1.2 | `prediction_of_local` | `L1/Gibbs.lean`, `L1/Prediction.lean` | proved |
| 1' | Cor 1.6 (⇐) | `count_of_predict` | (round 2) `L1/CountPredict.lean` | now sorry-free (depended on target 1) |
| 2 | Cor 1.6 (⇒), unconditional | `predict_of_count` | `L1/Chain.lean`, `L1/PredictCount.lean` | proved |
| 3 | Cor 1.6 (iff) | `count_iff_predict` | none | sorry-free (it was already a term built from the two directions) |

Final CI axiom report: `prediction_of_local`, `count_of_predict`, `predict_of_count`, `count_iff_predict` (and all round 1 and round 2 targets) depend only on `propext, Classical.choice, Quot.sound`. Remaining `sorryAx`: `rank_coord_ext`, `anchors_fixed_law`, `entropy_experiment`, `one_level`, `local_count`. No statement or definition was changed; `Statements.lean` only gained imports and replaced two `sorry` bodies.

## CI runs

| Run id | Content | Duration | Outcome |
|--------|---------|----------|---------|
| 50447257499 | Gibbs and Prediction, first attempt | 3m35s | failed: two errors in Gibbs.lean (anonymous-constructor elaboration of a filter; a `field_simp` leftover); Prediction not reached |
| 50447729509 | Gibbs fixes, Chain added | 4m40s | failed: `rw [hfib]` in Prediction did not match because the `DecidableEq` instance of the generic lemma differed from the concrete one; heartbeat timeout in `mask_bound` from the same instance clash |
| 50448286670 | `[DecidableEq β]` binders, `predict_of_count` wiring | 5m18s | failed: Chain only (`congr 1` closed its goal early; `.le` on a `≠ 0` hypothesis); Gibbs and Prediction compiled |
| 50448903145 | Chain fixes | 4m02s | failed: PredictCount only (`simpa` normal forms with `∘`, and a `rw` after `simpa` changed `1 / x` to `x⁻¹`); Chain compiled |
| 50449318393 | PredictCount fixes | 5m20s | success; axioms as above |

(The run list also shows 50447257499 as the first push of the round; no run was lost to infrastructure.)

## Routes (as briefed)

* A1 `gibbs` (generic, any `α β` with `[DecidableEq β]`): `Σ_X log(|F|/f X) ≤ |F| log k` from `log x ≤ x - 1` at `x = |F|/(k f X)` and `Σ_X 1/f X = k` (`sum_inv_fiber`, via `Finset.sum_fiberwise_of_maps_to`); then `log |F| = avg log f + avg log(|F|/f)`.
* A2 to A4: `hhat F M X` is the majority-vote matrix; label `lab F M X = (restriction of X to M as a function ↥M → Bool, hdist (hhat F M X) X)`, so at most `2^b (n²+1)` labels. `fiber_log_le`: a class has a common `Ĥ`, lies in `{Y ∈ 𝓗_n : hdist Ĥ Y ≤ max(n, D')}`, so `log |class| ≤ C max(n,D')/log n ≤ C (n + D')/log n` (`C ≥ 0` is derived from `LocalCountBound` at `n = d = 2`). `mismatch_sum`/`dprime_sum`: `Σ_X D'_M(X) = Σ_{c∉M} errMass F M c`, grouping by `cls F M` through `sum_by_class`.
* A5 (`prediction_aux`): average of `mask_bound` over all `b`-masks; `predErr` unfolded with `b < n²`.
* B1 to B5 (`Chain.lean`): `phi F j` is the mask average of `Slog F M = Σ_X log |cls F M X|`; `class_gain` shows `log 2 · errMass F M c ≤ Slog F M - Slog F (insert c M)` (class by class, using `mix_ge`: `P log(k/P) + Q log(k/Q) ≥ log 2 · min P Q`); `sum_succ_swap` is the double count (sigma finsets and `Finset.sum_bij'`); `phi_step : log 2 · e_j ≤ phi j - phi (j+1)` uses `C(N,j+1)(j+1) = C(N,j)(N-j)` (`Nat.choose_succ_right_eq`); `chain` telescopes; `exists_small_err` picks the minimiser of `predErr` on `range B`.
* B6 (`PredictCount.lean`): `ε_n = max(log|𝓗_n|/N_n, 1/log n)`, `r_n = √ε_n`, `B_n = ⌈r_n N_n⌉₊` as briefed; the proof of `good_b` gives `b < B_n ≤ n²`, `b ≤ r N + 1` and `0 ≤ e_b ≤ r/log 2` for `n ∈ S`, `n ≥ 3`, `r_n < 1`; `b_n` is chosen with `choose` (value 0 elsewhere), and both limits follow by squeeze along `atTop ⊓ 𝓟 S`.

## Statements believed false or vacuous

None found.

* `predict_of_count` does not use `hinf : S.Infinite`; the statement is true for finite `S` (the filter is then `⊥` and limits are trivial).
* The constant in `predict_of_count` is `log 2` rather than the paper's `2 log 2`; the statement carries no constant, so nothing depends on it.
* `prediction_of_local` quantifies `b < n²` and `F ⊆ 𝓗_n` nonempty; the proof uses exactly these.

## Notes

* A generic lemma that mentions `Finset.filter` or `Finset.image` on an abstract type must take its `DecidableEq` as a binder; otherwise its instance (classical) does not match the instance synthesised at concrete call sites, `rw` fails and unification can hit heartbeat timeouts on `Fintype`-based decidability.
* `simpa using h` rewrites `1 / x` to `x⁻¹` in the goal as well; when a later `rw` expects the original form, state the intermediate `Tendsto` as a `have` first.
