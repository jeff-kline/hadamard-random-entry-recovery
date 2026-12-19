import LocalCount.Adaptive.Defs
import LocalCount.Adaptive.Final

/-!
# Theorem 1.9 (adaptive identification), standalone

The pinned statement of Theorem 1.9, moved verbatim from `LocalCount.Adaptive` so that it builds
without importing `LocalCount.Statements`. Its import closure contains no placeholder; CI checks this
(`scripts/closure.sh`) on every run, independently of the rest of the project. Definitions:
`LocalCount.Adaptive.Defs`; description of the model: `LocalCount.Adaptive`.
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

/-- **Theorem 1.9 (adaptive identification).** There is an absolute constant `K` such that for every
binary code `X` of length `ℓ` and every `0 < p ≤ 1` with
`∑_{y ∈ X, y ≠ x} (1 - p)^{d(x,y)} ≤ 1/2` for all `x ∈ X`, a deterministic adaptive strategy of cost
at most `K p ℓ` identifies every codeword, in at most `(h + 1)²` rounds,
`h = 1 + ⌊log₂(ℓ/Δ)⌋`. Here `Δ ≥ 1` may be any lower bound for the minimum distance. -/
theorem adaptive_identification :
    ∃ K : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset (ι → Bool)) (p : ℝ) (Δ : ℕ),
      2 ≤ X.card → 0 < p → p ≤ 1 → 1 ≤ Δ →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y) →
      (∀ x ∈ X, ∑ y ∈ X.erase x, (1 - p) ^ hammingDist x y ≤ 1 / 2) →
      ∃ S : Strategy ι, ∀ x ∈ X, S.result x = x ∧
        (S.cost x : ℝ) ≤ K * p * Fintype.card ι ∧
        S.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 := by
  exact adaptive_identification_main

end LocalCount.Adaptive
