import LocalCount.Defs
import LocalCount.L1.Signs

/-!
# Corollary 1.7 (random signs), statements only

Random signs on a uniformly random set `M` of `s` cells are modelled by counting pairs
`(M, pattern)`: a pattern is a sign matrix that is `false` off `M` (so patterns on `M` are in
bijection with `{±1}^M`, and there are `2^s` of them). The probability `p_n` that some Hadamard
matrix agrees with the signs is the number of attainable pairs divided by `C(n², s) · 2^s`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount

/-- The pattern of `Y` on `M`: the entries of `Y` on `M`, and `false` elsewhere. -/
def restr {n : ℕ} (M : Finset (Cell n)) (Y : SignMatrix n) : SignMatrix n :=
  fun i j => if (i, j) ∈ M then Y i j else false

/-- `P_M`: patterns on `M` attained by Hadamard matrices. -/
def patterns {n : ℕ} (M : Finset (Cell n)) : Finset (SignMatrix n) :=
  (hadamards n).image (restr M)

/-- `U_M`: patterns on `M` attained by exactly one Hadamard matrix. -/
def uniquePatterns {n : ℕ} (M : Finset (Cell n)) : Finset (SignMatrix n) :=
  (patterns M).filter fun P => ((hadamards n).filter fun Y => restr M Y = P).card = 1

/-- `p_n`: probability that some Hadamard matrix agrees with uniformly random signs on a
uniformly random set of `s` cells. -/
def completionProb (n s : ℕ) : ℝ :=
  (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns M).card : ℝ)) /
    ((Nat.choose (n ^ 2) s : ℝ) * 2 ^ s)

/-- Probability that exactly one Hadamard matrix agrees with the random signs. -/
def uniqueCompletionProb (n s : ℕ) : ℝ :=
  (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((uniquePatterns M).card : ℝ)) /
    ((Nat.choose (n ^ 2) s : ℝ) * 2 ^ s)

/-- The pigeonhole half of Corollary 1.7, unconditional: `p_n ≤ |𝓗_n| 2^{-s}` for `s ≤ n²`. -/
theorem completionProb_le {n s : ℕ} (hs : s ≤ n ^ 2) :
    completionProb n s ≤ ((hadamards n).card : ℝ) / 2 ^ s := by
  exact L1.completionProb0_le hs

/-- **Corollary 1.7 (random signs)**, conditional on Theorem 1.2 with constant `C`. Let `n ≥ 2` with
`𝓗_n ≠ ∅`, `2C / log n ≤ q ≤ 1`, `s = ⌈q n²⌉`, `δ = n² e^{-qn/2}`. Then
`(1 - δ) |𝓗_n| 2^{-s} ≤ p_n ≤ |𝓗_n| 2^{-s}`, the probability of exactly one completion is at least
`(1 - δ) p_n`, `p_n ≤ exp(C n²/log n - s log 2)`, and, if `δ ≤ 1/2`,
`log₂ |𝓗_n| = s + log₂ p_n + θ` with `0 ≤ θ ≤ 2δ`. -/
theorem random_signs_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (hne : (hadamards n).Nonempty) {q : ℝ} (hq : 2 * C / Real.log n ≤ q) (hq1 : q ≤ 1) :
    let s := ⌈q * (n : ℝ) ^ 2⌉₊
    let δ := (n : ℝ) ^ 2 * Real.exp (-(q * n / 2))
    (1 - δ) * ((hadamards n).card : ℝ) / 2 ^ s ≤ completionProb n s ∧
      completionProb n s ≤ ((hadamards n).card : ℝ) / 2 ^ s ∧
      (1 - δ) * completionProb n s ≤ uniqueCompletionProb n s ∧
      completionProb n s ≤ Real.exp (C * (n : ℝ) ^ 2 / Real.log n - s * Real.log 2) ∧
      (δ ≤ 1 / 2 → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * δ ∧
        Real.logb 2 ((hadamards n).card : ℝ) = s + Real.logb 2 (completionProb n s) + θ) := by
  intro s δ
  have hs1 : q * (n : ℝ) ^ 2 ≤ s := Nat.le_ceil _
  have hs2 : s ≤ n ^ 2 := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (sq_nonneg (n : ℝ))]
  exact L1.random_signs_aux hC hn hne hq s hs1 hs2 δ rfl

end LocalCount
