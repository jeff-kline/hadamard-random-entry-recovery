# Round 13 report (L3: Z-norm side condition, E4 corrections, M7 cost)

CI: run 50519125602 failed (ZNorm missing import; two small proof errors in CostM7),
run 50520120428 (commit 05b628d) is green. 2 of 14 runs used. `#print axioms` for every new main
lemma shows only [propext, Classical.choice, Quot.sound].

## Delivered (files under lean/LocalCount/Level/)

* `ZNorm.lean`: `l1_Zset_le (P : RowProblem m t) S aS C (hC : ∀ i ∉ S, C i ⊆ K P aS S i) :
  ∀ z ∈ Zset P S C, Entropy.l1 z ≤ P.u`. This discharges `hZ` of round 12's `cost5`.
* `CostM7.lean`:
  * `Entropy.m7_tower`: `Σ_y f y * qcond F S j y = Σ_y f y * 1[y j ≠ 0]` for `f` constant on prefix classes.
  * `Entropy.m7_sum_small_le`: `(Σ_y Σ_{j∈S} 1[y j≠0] 1[qcond<ρ]) * log(1/ρ) ≤ |F| log|F|`.
  * `m7_expect_N_le`: `E[N] * log(1/ρ0) ≤ Σ_τ ν(τ) log|τ.reps|`.
  * `m7_expect_A1_le`: `E A1 ≤ s*(k u)` assuming `Σ_τ ν(τ) log|τ| ≤ log(1/ρ0) (k u) s²`.
  * `m7_expect_B2_le`: `E B2 ≤ δ (k u)` assuming `c * pj ≤ δ ρ0` for `j ∉ D`.
  * `m7_l1_msg7_le`: pointwise `‖msg7_i‖₁ ≤ A1(ω_i) + B2(ω,i)`.
  * `m7_expect_l1_le`: `E Σ_i ‖msg7_i‖₁ ≤ c (s + δ) (k u)`.
  * `cost7`: with `hpiv` (every good index has ≤ n pivots) and `lam > 0`,
    `H(M7 | prefix) ≤ lam * E Σ_i ‖msg7_i‖₁ + c n log((1+e^{-lam})/(1-e^{-lam}))`.
  * `cost7_bound`: `cost7` combined with the E4 bound, giving
    `≤ lam * c (s+δ)(k u) + c n log(...)`.

## Paper vs Lean

| Paper | Lean | Note |
|---|---|---|
| `E‖X‖₁ ≤ (c-1) w (√(8L/a) + e^{-a/8})` | `c (s + δ) w`, `s>0` free with `Σ ν log|τ| ≤ log(1/ρ0) w s²`, `δ ρ0 ≥ c pj` | Factor `c` vs `c-1` (weaker, harmless). Cauchy-Schwarz replaced by pointwise AM-GM; with `log(1/ρ0)=a/8`, `s=√(8L/a)` it matches. Extra hypotheses `s>0` (case `L=0` needs a separate argument) and `hdel`. |
| pivots ≤ `2(w+d0)` slots | `n` is a parameter with hypothesis `hpiv` | EXTRA HYPOTHESIS. Not derived here from `card_pivots_le` / `rank_coord_ext`. |
| Entropy of integer array | `ent_int_array_le` via `m7cmp` (orderEmbOfFin compression, injective on pivot-supported vectors) | Re-encoding, no loss. |
| `hZ` for cost5 | proved by `l1_Zset_le` | Needs `C i ⊆ K` for `i ∉ S`. |

## Not done
* Target 4 (bundling): defining `bad`, `Iof`, `Uf = L.U √R`, `D = Dset ν (e^{-a/4}/c)`, `ρ0 = e^{-a/8}`, deriving `hpiv` from `card_pivots_le` + `rank_coord_ext` (J_i ⊆ K, |K\J_i| ≤ w, Good gives dim ≤ d0), `hdel`, and summing the eight costs into one bound on `H(Y|T)`.
* Target 5 (E5 algebra), and the `L = 0` case for `s > 0`.
