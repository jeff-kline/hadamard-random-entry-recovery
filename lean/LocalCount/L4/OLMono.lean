import LocalCount.L4.Chain

/-!
# Nonnegative constant in the one-level inequality

`OLBody L a₀ C₂` implies `OLBody L a₀ (max C₂ 0)` for `a₀ > 0`: the right-hand sides only grow, since
`H_k ≥ 0` and `a^{-1/3} ≥ 0`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

lemma OLBody_max (L : LatticeFacts) {a₀ C₂ : ℝ} (ha0 : 0 < a₀) (h : OLBody L a₀ C₂) :
    OLBody L a₀ (max C₂ 0) := by
  unfold OLBody
  intro m t P k hk hu w a ha R ε c S aS C hC
  obtain ⟨μ, hμ, hall⟩ := h m t P k hk hu ha S aS C hC
  refine ⟨μ, hμ, fun A hA hag => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hall A hA hag
  have hapos : 0 < a := lt_of_lt_of_le ha0 ha
  have hnn : 0 ≤ (m : ℝ) * a ^ (-(4 : ℝ)) / Real.log m :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hapos.le _))
      (Real.log_natCast_nonneg m)
  have hy : 0 ≤ a ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg hapos.le _
  have hle : C₂ ≤ max C₂ 0 := le_max_left _ _
  refine ⟨?_, h2, ?_⟩
  · refine le_trans h1 ?_
    have e1 : C₂ * (m : ℝ) * a ^ (-(4 : ℝ)) / Real.log m =
        C₂ * ((m : ℝ) * a ^ (-(4 : ℝ)) / Real.log m) := by ring
    have e2 : max C₂ 0 * (m : ℝ) * a ^ (-(4 : ℝ)) / Real.log m =
        max C₂ 0 * ((m : ℝ) * a ^ (-(4 : ℝ)) / Real.log m) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right hle hnn
  · refine le_trans h3 ?_
    have hH' := Hk_nonneg P S C (k * c)
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hle) hy) (add_nonneg hH' zero_le_one)]

end LocalCount.L4
