import Mathlib

/-!
# Eventual comparisons of powers of `log` with powers of `x`
-/

open Filter Asymptotics

namespace LocalCount.L4

lemma log_pow_le_rpow (c ε : ℝ) (k : ℕ) (hε : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → c * Real.log x ^ k ≤ x ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hε).def
    (show 0 < 1 / (|c| + 1) by positivity)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h
  refine ⟨max M 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hM x (le_trans (le_max_left _ _) hx)
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hxs : 0 < x ^ ε := Real.rpow_pos_of_pos (by linarith) _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _), Real.norm_of_nonneg hxs.le,
    Real.rpow_natCast] at h1
  have hp : 0 ≤ Real.log x ^ k := pow_nonneg hl _
  have hc : 0 < |c| + 1 := by positivity
  calc c * Real.log x ^ k ≤ |c| * Real.log x ^ k :=
        mul_le_mul_of_nonneg_right (le_abs_self c) hp
    _ ≤ (|c| + 1) * Real.log x ^ k := by nlinarith [abs_nonneg c]
    _ ≤ (|c| + 1) * (1 / (|c| + 1) * x ^ ε) := mul_le_mul_of_nonneg_left h1 hc.le
    _ = x ^ ε := by field_simp

end LocalCount.L4
