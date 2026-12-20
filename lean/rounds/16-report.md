# Round 16 report (Sonnet): Proposition 3.1 (`one_level`) proved

CI runs used: 5 of 14.
* 50533432143 (target 1; failed: one `rw [div_eq_mul_inv]` hit `a/4` instead of the target division)
* 50535419167 (full chain; failed: two `Option.noConfusion` uses)
* 50537272651 (failed: missing type ascription `Rep m k` in `hk_core`)
* 50538586122 (SUCCESS: all new lemmas and `one_level_proved` with standard axioms)
* 50541184291 (commit 0bc4bc1, delegation from `Level/Statements.lean`): SUCCESS, 26m50s (close to the 30-minute workflow timeout).

## New files (all under `lean/LocalCount/Level/`, imported from `LocalCount.lean`, audit lines added)
* `LawCompat.lean`: `law_exists_c`, a copy of the proof of the pinned `law_exists` (same statement), so the one-level chain does not import `Statements.lean`. `OneLevelLaw.lean` now imports `LawCompat` and `EntropyExperimentProof` instead of `Statements`.
* `OneLevelAnchors.lean`: `sdiff_bound` (target 1).
* `OneLevelDim.lean`: `drop V U = dim V - dim (V ⊓ U^⊥)` (the paper's `dim π_U V`), `drop_sup`, `drop_finsup`, `dim_le_drop`, `exists_fiber`, `dim_le_m`.
* `OneLevelRefine.lean`: `exists_good_J` (averaging), `refine_one` (loop for one position), `refine_loop` (all positions).
* `OneLevelRep.lean`: `subset_round`, sign/`chg` lemmas, `reps_mono`, `Zset_mono`, labels `lab`, `Law.prob_mono`, `markov_card`, `good_dim`.
* `OneLevelCostArith.lean`: `cost_arith`.
* `OneLevelHk.lean`: `mem_WS_of_anchor`, `hk_core` (the Hk bound with explicit cost).
* `OneLevelProved.lean`: `one_level_proved` (pinned statement copied verbatim; `diff` of the statement text against `Level/Statements.lean` is empty).

## Main statements
* `sdiff_bound : ∃ C, ∀ m t, 2 ≤ m → ∀ A μ S a, 3 ≤ a → μ.meanCard ≤ 3 e m e^{-a/4} → ((round L A (2a²) μ (a^-6) S \ S).card : ℝ) ≤ C m a^-4 / log m`, `C = 150 e 48^12`.
* `hk_core`: for any law `μ` with the law property of Lemma 3.3 (`hμ`), `log |Y_k(C')| ≤ Θ k u + k log(2t+2) + k (m/θ)(ν - log ε)`, `θ = m^{4/5}`, given the catalogue bound `hcat : ∀ W', classesMod(...) ≤ e^ν` (instantiated from `cheap_classes`, `ν = max(Cnu,0) m^{2/5} log^4(3m)`).
* `cost_arith`: `k log(2t+2) + k (m/m^{4/5})(ν + 6 log a) ≤ C6 (k u)/a` for `m ≥ 2`, `t ≤ m`, `u ≥ m^{9/10}`, `3 ≤ a ≤ 1 + (log m)/10`, with `C6 = 34^5 (max(Cnu,0) + 9)`.
* `one_level_proved L` = pinned `one_level`; `Level/Statements.lean` closes with `exact one_level_proved L`.

## Axioms (run 50538586122, `#print axioms`)
`law_exists_c`, `sdiff_bound`, `refine_one`, `refine_loop`, `good_dim`, `markov_card`, `cost_arith`, `hk_core`, `one_level_proved`: all `[propext, Classical.choice, Quot.sound]`.

## Paper vs Lean
| Item | Paper | Lean |
|---|---|---|
| Law, `E|J| ≤ 3em e^{-a/4}` | Lemma 3.3, `level_law_exists` | same (round 15) |
| `|S'\S|` | `3e a^6 e^{-a/4} m (10 log(2a²)/log m + 2 m^{-1/10}) ≤ C₂ m a^-4/log m` | `C_A = 150 e 48^12`; uses `log(2a²) ≤ 3a`, `log m ≤ 20⌊m^{1/10}⌋`, `a^11 e^{-a/4} ≤ 48^12`; needs only `m ≥ 2, a ≥ 3` (no `m ≥ m0`) |
| anchors survive | true row cheap w.p. ≥ 1-ε | `anchor_mem_outLists` (round 15) |
| label/sign pigeonhole | cost `k log(2t+2)` | `exists_fiber` with `|patterns| = (2(t+1))^k` (same) |
| refinement loop | at most `m^{1/5}` steps, each cost `log(1/ε) + ν_m` | `refine_one`: `n θ ≤ dim V ≤ m`, so `n ≤ m/θ = m^{1/5}`; per-step factor `e^ν/ε` (same); needs `ε ≤ 1/2` (paper uses "`>1/2 ≥ ε`", same) |
| dimension drop | `dim π_{U_J} V_ℓ` | `drop V U = dim V - dim(V ∩ U^⊥)` (equal over `ℚ`, `U ∩ U^⊥ = 0` proved as `orth_inf_self`) |
| `U_R(V_{I,b} ∩ E_J) ⊆ U_J` | Lemma 2.3(b) | `L.U_mono` (applied to `V ∩ E_J ≤ W ∩ E_J`) |
| `dim U_R(V_{I,b}∩E_J) ≤ Σ_{ℓ∉I} dim π V_ℓ` | subadditivity of projections | `drop_finsup` (subadditivity via `dim(A+B)+dim(A∩B)`) + `dim_le_drop` |
| Markov for `I(J)` | `E|I(J)| ≤ 2εk`, `P(|I|>2βk) ≤ ε/β = β` | `markov_card` with `ε ≤ β²` (`ε = β²` exactly here) |
| Cost per `w` | `C₆/a` for large `m` | `cost_arith`: `C6 (k u)/a` with `C6 = 34^5(max(Cnu,0)+9)`, valid for all `m ≥ 2` (no largeness needed) |
| `a₀` | "large enough" | `a₀ = max 3 (max a₁ (1 + log(m0+1)/10))`, `a₁` from `level_law_exists` (so `m ≥ m0`) |
| `C₂` | `max(C₁ + C₆, C_A)` | `max(C₃ + 1 + C₆, C_A)` (`C₁ = C₃ + 1`; `C₆/a ≤ C₆ a^{-1/3}` uses `a ≥ 1`) |

## Vacuity check and findings
* Extra hypotheses: none beyond the pinned statement. The constants `a₀, C₂` depend on `L` through `m0` and `Cnu` (as stated in the pinned scope note).
* The hypothesis `∀ j ∈ S, A j = aS j` of the pinned statement is **not used** by the proof (the law property is about types only and the anchor equations are stated for `A` itself); likewise `IsRealization` is used only for `anchor_mem_outLists` (the equations `⟨a_i, a_j⟩ = G_ij`). So the formal statement is slightly stronger than the paper's in that respect; harmless.
* `hk_core` does not need `A` to be a realization: the bound holds for any family `A` and any law with the law property.
* Formal constant choices that differ from the paper: `C_A` explicit; `C₆` depends on `Cnu`; `a₀` includes `m0`; none is a gap.
* `Level/Statements.lean` diff (statement text unchanged, byte-identical to `one_level_proved`):
  * `import LocalCount.Level.OneLevelProved` added after `import LocalCount.Level.EntropyExperimentProof`;
  * `sorry` of `one_level` replaced by `exact one_level_proved L`.

## Final axioms (run 50541184291)
`one_level` and `one_level_proved`: `[propext, Classical.choice, Quot.sound]`. `local_count` still has `sorryAx`. Note the CI job now takes about 27 minutes of the 30-minute limit; consider raising `timeout-minutes` (`.github/` is pinned, not edited).

## Remaining work
`one_level` is closed. The import closure of `LocalCount.Level.Statements` contains no placeholder. What remains for L3 (not this round): the proof of Theorem 1.1 / Proposition 5.2 consumers (`local_count`, still `sorry`), which use `one_level` and `entropy_experiment`.
