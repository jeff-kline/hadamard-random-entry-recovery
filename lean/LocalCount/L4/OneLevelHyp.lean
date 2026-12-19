import LocalCount.Level.Defs

/-!
# The one-level inequality as a hypothesis

`OneLevelStatement L` is the body of the pinned theorem `LocalCount.Level.one_level` (Proposition 3.1),
copied verbatim, with the lattice package `L` as an explicit argument. `OneLevelAdapter` proves that
this copy is `one_level L` (and so reports an unproved placeholder until L3 is finished). No strict closure imports
the adapter.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

/-- The inner body of Proposition 3.1 for given constants. -/
def OLBody (L : LatticeFacts) (a₀ C₂ : ℝ) : Prop :=
  ∀ (m t : ℕ) (P : RowProblem m t) (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let ε : ℝ := a ^ (-(6 : ℝ))
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ (S : Finset (Fin t)) (aS : Fin t → IVec m) (C : Fin t → Finset (IVec m)),
        (∀ i, i ∉ S → C i ⊆ K P aS S i) →
        ∃ μ : Law m, μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) ∧
          ∀ A : Fin t → IVec m, IsRealization P A → (∀ j ∈ S, A j = aS j) →
            let S' := round L A R μ ε S
            let C' := outLists L P A R μ ε S' C
            ((S' \ S).card : ℝ) ≤ C₂ * m * a ^ (-(4 : ℝ)) / Real.log m ∧
            (∀ i, i ∉ S' → A i ∈ C i → A i ∈ C' i) ∧
            Hk P S' C' k ≤ (1 + C₂ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
              C₂ * a ^ (-(1 : ℝ) / 3)

/-- Proposition 3.1 (`LocalCount.Level.one_level`), copied verbatim. -/
def OneLevelStatement (L : LatticeFacts) : Prop :=
  ∃ a₀ C₂ : ℝ, 3 ≤ a₀ ∧ ∀ (m t : ℕ) (P : RowProblem m t) (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let ε : ℝ := a ^ (-(6 : ℝ))
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ (S : Finset (Fin t)) (aS : Fin t → IVec m) (C : Fin t → Finset (IVec m)),
        (∀ i, i ∉ S → C i ⊆ K P aS S i) →
        ∃ μ : Law m, μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) ∧
          ∀ A : Fin t → IVec m, IsRealization P A → (∀ j ∈ S, A j = aS j) →
            let S' := round L A R μ ε S
            let C' := outLists L P A R μ ε S' C
            ((S' \ S).card : ℝ) ≤ C₂ * m * a ^ (-(4 : ℝ)) / Real.log m ∧
            (∀ i, i ∉ S' → A i ∈ C i → A i ∈ C' i) ∧
            Hk P S' C' k ≤ (1 + C₂ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
              C₂ * a ^ (-(1 : ℝ) / 3)

lemma oneLevel_iff (L : LatticeFacts) :
    OneLevelStatement L ↔ ∃ a₀ C₂ : ℝ, 3 ≤ a₀ ∧ OLBody L a₀ C₂ := Iff.rfl

end LocalCount.L4
