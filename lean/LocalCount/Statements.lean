import LocalCount.Defs
import LocalCount.L1.Prediction
import LocalCount.L1.Chain
import LocalCount.L1.PredictCount
import LocalCount.L1.CountPredict
import LocalCount.L1.Pigeonhole
import LocalCount.L1.Distance
import LocalCount.L1.AllTargets
import LocalCount.L1.Recovery
import LocalCount.L1.Sampling2

/-!
# Pinned statements, tier L1 (milestone L0: statements only)

Each statement is paired with the paper item it formalizes. Theorem 1.2 (the local count) is not
proved at this tier; it enters as the hypothesis `LocalCountBound C`.

All three sampling models of Theorem 1.1 are stated (`recovery_of_local`,
`recovery_bernoulli_of_local`, `recovery_replacement_of_local`). Not formalized at this tier:
Remark 1.8 (noise). Theorem 1.2 is the `Prop` `LocalCountStatement`; its conditional formal
verification is `local_count_of_inputs` in `LocalCount/Final.lean`.
-/

open Finset Filter Topology

noncomputable section
open Classical

namespace LocalCount

/-- **Lemma 5.1.** Distinct Hadamard matrices of order `n` differ in at least `n` entries. -/
theorem dist_ge {n : ℕ} {H Y : SignMatrix n} (hH : H ∈ hadamards n) (hY : Y ∈ hadamards n)
    (hne : H ≠ Y) : n ≤ hdist H Y := by
  exact L1.dist_ge_aux (L1.mem_hadamards.mp hH) (L1.mem_hadamards.mp hY) hne

/-- **Theorem 1.1 (recovery), conditional on Theorem 1.2**, for a uniformly random set of
`⌈q n²⌉` cells. With `C' = 2C`: for `n ≥ 2`, a fixed `H ∈ 𝓗_n` and `C'/log n ≤ q ≤ 1`, the
fraction of such masks on which some other Hadamard matrix agrees with `H` is at most
`n² e^{-qn/2}`. -/
theorem recovery_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : H ∈ hadamards n) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    ((badMasks H ⌈q * (n : ℝ) ^ 2⌉₊).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) ⌈q * (n : ℝ) ^ 2⌉₊ : ℝ) := by
  exact L1.recovery_aux hC hn (L1.mem_hadamards.mp hH) hq _ (Nat.le_ceil _)

/-- **Proposition 1.3 (all targets at once).** Let `n ≥ 2` be an order for which Hadamard matrices
exist. For every set `M` of at most `n²/4` cells there are distinct `Y, Y' ∈ 𝓗_n` that agree on
`M`. -/
theorem all_targets {n : ℕ} (hn : 2 ≤ n) (hex : (hadamards n).Nonempty)
    (M : Finset (Cell n)) (hM : 4 * M.card ≤ n ^ 2) :
    ∃ Y ∈ hadamards n, ∃ Y' ∈ hadamards n, Y ≠ Y' ∧ AgreeOn M Y Y' := by
  exact L1.all_targets_aux hn hex M hM

/-- **Proposition 1.4 (pigeonhole), main inequality**, multiplied by `|F|`: for a nonempty family
`F`, a law on masks of at most `b` cells independent of `X`, and `B ≥ 1`,
`P(#{Y ∈ F : Y = X on M} ≤ B) · |F| ≤ 2^b B`. -/
theorem pigeonhole {n b : ℕ} (F : Finset (SignMatrix n)) (hF : F.Nonempty) (μ : MaskLaw n b)
    {B : ℝ} (hB : 1 ≤ B) :
    smallClassMass μ F B ≤ 2 ^ b * B := by
  exact L1.pigeonhole_main F μ hB

/-- **Proposition 1.4 (i).** If for some fixed `p > 0` and some `b_n = o(N_n)`, for all large `n`
a random set of `b_n` cells (independent of `X`) determines a uniformly random `X ∈ 𝓗_n` with
probability at least `p`, then `log |𝓗_n| = o(N_n)`. -/
theorem pigeonhole_small_count (b : ℕ → ℕ) (μ : ∀ n, MaskLaw n (b n)) {p : ℝ} (hp : 0 < p)
    (hb : Tendsto (fun n => (b n : ℝ) / Nscale n) atTop (𝓝 0))
    (hsucc : ∀ᶠ n in atTop,
      p * ((hadamards n).card : ℝ) ≤ smallClassMass (μ n) (hadamards n) 1) :
    Tendsto (fun n => Real.log (max 1 ((hadamards n).card : ℝ)) / Nscale n) atTop (𝓝 0) := by
  exact L1.pigeonhole_small_count_aux b μ hp hb hsucc

/-- **Proposition 1.4 (ii)**, for one order `n`: if `log |𝓗_n| ≥ c N_n`, then every random set
of at most `c N_n / (2 log 2)` cells, independent of `X`, determines a uniformly random
`X ∈ 𝓗_n` with probability at most `e^{-c N_n / 2}`. -/
theorem pigeonhole_large_count {n b : ℕ} {c : ℝ} (hc : 0 < c) (hex : (hadamards n).Nonempty)
    (hcount : c * Nscale n ≤ Real.log (hadamards n).card)
    (hb : (b : ℝ) ≤ c * Nscale n / (2 * Real.log 2)) (μ : MaskLaw n b) :
    smallClassMass μ (hadamards n) 1 ≤
      Real.exp (-(c * Nscale n / 2)) * ((hadamards n).card : ℝ) := by
  exact L1.pigeonhole_large_count_aux hex hcount hb μ

/-- **Corollary 1.5 (prediction), conditional on Theorem 1.2.** For `n ≥ 2`, nonempty
`F ⊆ 𝓗_n` and `0 ≤ b < n²`,
`log |F| ≤ b log 2 + log(n² + 1) + C (n + (n² − b) e_b) / log n`. -/
theorem prediction_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (F : Finset (SignMatrix n)) (hF : F ⊆ hadamards n) (hne : F.Nonempty) {b : ℕ}
    (hb : b < n ^ 2) :
    Real.log F.card ≤ b * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) +
      C * (n + ((n : ℝ) ^ 2 - b) * predErr F b) / Real.log n := by
  exact L1.prediction_aux hC hn F hF hne hb

/-- **Corollary 1.6, direction ⇒ (unconditional).** Let `S` be an infinite set of orders with
`𝓗_n ≠ ∅`. If `log |𝓗_n| = o(N_n)` along `S`, there are `b_n = o(N_n)` with `e_{b_n}(𝓗_n) → 0`
along `S`. -/
theorem predict_of_count (S : Set ℕ) (hinf : S.Infinite)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty)
    (hcount : Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0)) :
    ∃ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ∧
      Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  exact L1.predict_of_count_aux S hex hcount

/-- **Corollary 1.6, direction ⇐, conditional on Theorem 1.2.** -/
theorem count_of_predict {C : ℝ} (hC : LocalCountBound C) (S : Set ℕ) (hinf : S.Infinite)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0))
    (he : Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0)) :
    Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  exact L1.count_of_predict_aux S hex b hb he
    (fun n hn F hF hne b' hb' => prediction_of_local hC hn F hF hne hb')

/-- **Corollary 1.6 (counting is prediction), conditional on Theorem 1.2.** Let `S` be an
infinite set of orders with `𝓗_n ≠ ∅`. Then `log |𝓗_n| = o(N_n)` along `S` if and only if
there are `b_n = o(N_n)` with `e_{b_n}(𝓗_n) → 0` along `S`. Theorem 1.2 is used only for ⇐. -/
theorem count_iff_predict {C : ℝ} (hC : LocalCountBound C) (S : Set ℕ) (hinf : S.Infinite)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty) :
    Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ↔
      ∃ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ∧
        Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0) :=
  ⟨predict_of_count S hinf hex, fun ⟨b, hb, he⟩ => count_of_predict hC S hinf hex b hb he⟩

/-- Sets of cells (any size) on which some Hadamard matrix other than `H` agrees with `H`. -/
def badSets {n : ℕ} (H : SignMatrix n) : Finset (Finset (Cell n)) :=
  univ.filter fun M => ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y

/-- **Theorem 1.1, model 2 (each cell independently with probability `q`)**, conditional on
Theorem 1.2: the probability that the observed set is bad is at most `n² e^{-qn/2}`. -/
theorem recovery_bernoulli_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : H ∈ hadamards n) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    ∑ M ∈ badSets H, q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) := by
  exact L1.recovery_bernoulli_aux hC hn (L1.mem_hadamards.mp hH) hq hq1

/-- **Theorem 1.1, model 3 (`⌈q n²⌉` independent uniform draws with replacement)**, conditional
on Theorem 1.2. There are `(n²)^s` draw sequences. -/
theorem recovery_replacement_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : H ∈ hadamards n) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    (((univ : Finset (Fin ⌈q * (n : ℝ) ^ 2⌉₊ → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * ((n : ℝ) ^ 2) ^ ⌈q * (n : ℝ) ^ 2⌉₊ := by
  exact L1.recovery_replacement_aux hC hn (L1.mem_hadamards.mp hH) hq _ (Nat.le_ceil _)

/-- Theorem 1.2 of the paper, unconditional. The paper proves it; this formalization does not.
It is recorded for fidelity and future integration. -/
def LocalCountStatement : Prop := ∃ C : ℝ, LocalCountBound C

end LocalCount
