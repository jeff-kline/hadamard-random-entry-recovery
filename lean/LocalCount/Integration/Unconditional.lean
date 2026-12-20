import LocalCount.Integration.CheckpointB
import LocalCount.Statements
import LocalCount.RandomSigns
import LocalCount.Adaptive

/-!
# Unconditional consequences (v1.1)

`LocalCount.local_count` proves Theorem 1.2 (`LocalCountStatement`) with no assumed lattice facts.
Each result below unpacks the constant `C` of Theorem 1.2 and applies the corresponding conditional
theorem, whose statement is unchanged: the three sampling models of Theorem 1.1, Corollary 1.5,
Corollary 1.6, Corollary 1.7 and Corollary 1.10. Where the paper's statement involves the
constant of Theorem 1.2, the result asserts `LocalCountBound C` for the same `C`.
-/

open Finset Filter Topology

noncomputable section
open scoped Classical

namespace LocalCount.Unconditional

/-- **Theorem 1.1**, uniformly random set of `⌈q n²⌉` cells. -/
theorem recovery : ∃ C : ℝ, LocalCountBound C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ H ∈ hadamards n, ∀ q : ℝ,
    2 * C / Real.log n ≤ q → q ≤ 1 →
    ((badMasks H ⌈q * (n : ℝ) ^ 2⌉₊).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) ⌈q * (n : ℝ) ^ 2⌉₊ : ℝ) := by
  obtain ⟨C, hC⟩ := local_count
  exact ⟨C, hC, fun n hn H hH q hq hq1 => recovery_of_local hC hn hH hq hq1⟩

/-- **Theorem 1.1**, each cell observed independently with probability `q`. -/
theorem recovery_bernoulli : ∃ C : ℝ, LocalCountBound C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ H ∈ hadamards n, ∀ q : ℝ,
    2 * C / Real.log n ≤ q → q ≤ 1 →
    ∑ M ∈ badSets H, q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) := by
  obtain ⟨C, hC⟩ := local_count
  exact ⟨C, hC, fun n hn H hH q hq hq1 => recovery_bernoulli_of_local hC hn hH hq hq1⟩

/-- **Theorem 1.1**, `⌈q n²⌉` independent uniform draws with replacement. -/
theorem recovery_replacement : ∃ C : ℝ, LocalCountBound C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ H ∈ hadamards n, ∀ q : ℝ,
    2 * C / Real.log n ≤ q → q ≤ 1 →
    (((univ : Finset (Fin ⌈q * (n : ℝ) ^ 2⌉₊ → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * ((n : ℝ) ^ 2) ^ ⌈q * (n : ℝ) ^ 2⌉₊ := by
  obtain ⟨C, hC⟩ := local_count
  exact ⟨C, hC, fun n hn H hH q hq hq1 => recovery_replacement_of_local hC hn hH hq hq1⟩

/-- **Corollary 1.5 (prediction).** -/
theorem prediction : ∃ C : ℝ, LocalCountBound C ∧
    ∀ n : ℕ, 2 ≤ n → ∀ F : Finset (SignMatrix n),
    F ⊆ hadamards n → F.Nonempty → ∀ b : ℕ, b < n ^ 2 →
    Real.log F.card ≤ b * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) +
      C * (n + ((n : ℝ) ^ 2 - b) * predErr F b) / Real.log n := by
  obtain ⟨C, hC⟩ := local_count
  exact ⟨C, hC, fun n hn F hF hne b hb => prediction_of_local hC hn F hF hne hb⟩

/-- **Corollary 1.6 (counting is prediction).** -/
theorem counting_iff_prediction (S : Set ℕ) (hinf : S.Infinite)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty) :
    Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ↔
      ∃ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ∧
        Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  obtain ⟨C, hC⟩ := local_count
  exact count_iff_predict hC S hinf hex

/-- **Corollary 1.7 (random signs).** -/
theorem random_signs : ∃ C : ℝ, LocalCountBound C ∧
    ∀ n : ℕ, 2 ≤ n → (hadamards n).Nonempty → ∀ q : ℝ,
    2 * C / Real.log n ≤ q → q ≤ 1 →
    let s := ⌈q * (n : ℝ) ^ 2⌉₊
    let δ := (n : ℝ) ^ 2 * Real.exp (-(q * n / 2))
    (1 - δ) * ((hadamards n).card : ℝ) / 2 ^ s ≤ completionProb n s ∧
      completionProb n s ≤ ((hadamards n).card : ℝ) / 2 ^ s ∧
      (1 - δ) * completionProb n s ≤ uniqueCompletionProb n s ∧
      completionProb n s ≤ Real.exp (C * (n : ℝ) ^ 2 / Real.log n - s * Real.log 2) ∧
      (δ ≤ 1 / 2 → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * δ ∧
        Real.logb 2 ((hadamards n).card : ℝ) = s + Real.logb 2 (completionProb n s) + θ) := by
  obtain ⟨C, hC⟩ := local_count
  exact ⟨C, hC, fun n hn hne q hq hq1 => random_signs_of_local hC hn hne hq hq1⟩

/-- **Corollary 1.10 (adaptive identification of Hadamard matrices).** -/
theorem adaptive_hadamard :
    ∃ K' : ℝ, ∀ n : ℕ, 2 ≤ n → (hadamards n).Nonempty →
      ∃ S : Adaptive.Strategy (Cell n), ∀ H ∈ hadamards n,
        S.result (Adaptive.flat H) = Adaptive.flat H ∧
        (S.cost (Adaptive.flat H) : ℝ) ≤ K' * (n : ℝ) ^ 2 / Real.log n ∧
        (S.rounds (Adaptive.flat H) : ℝ) ≤ K' * Real.log n ^ 2 := by
  obtain ⟨C, hC⟩ := local_count
  exact Adaptive.adaptive_hadamard_of_local hC

end LocalCount.Unconditional

#print axioms LocalCount.local_count
#print axioms LocalCount.Unconditional.recovery
#print axioms LocalCount.Unconditional.recovery_bernoulli
#print axioms LocalCount.Unconditional.recovery_replacement
#print axioms LocalCount.Unconditional.prediction
#print axioms LocalCount.Unconditional.counting_iff_prediction
#print axioms LocalCount.Unconditional.random_signs
#print axioms LocalCount.Unconditional.adaptive_hadamard
