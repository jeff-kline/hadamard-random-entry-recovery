import LocalCount.L4.Stage

/-!
# The trivial range bounds for the row theorem (plan §5, last paragraph)

Counting the rows independently gives `ℒ(F) ≤ m u log(3em/u)` for every `u ≤ m`. For `u < m^{9/10}`
this is at most `23 m^{39/20}`; for bounded `m` it is a constant.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma rows_init_bound (P : RowProblem m t) (hum : P.u ≤ m) (F : Finset (Fin t → IVec m))
    (hreal : ∀ A ∈ F, IsRealization P A) :
    logc F ≤ m * (P.u * Real.log (3 * Real.exp 1 * m / (P.u : ℝ))) := by
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hum' : (P.u : ℝ) ≤ m := by exact_mod_cast hum
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le one_pos (le_trans hu1 hum')
  have hu0 : (0 : ℝ) < P.u := lt_of_lt_of_le one_pos hu1
  have hlog0 : 0 ≤ Real.log (3 * Real.exp 1 * m / (P.u : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hu0]
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hB0 : 0 ≤ (P.u : ℝ) * Real.log (3 * Real.exp 1 * m / (P.u : ℝ)) :=
    mul_nonneg hu0.le hlog0
  by_cases hF : F.Nonempty
  · obtain ⟨A0, hA0⟩ := hF
    have hσ := initState_inv P F ⟨A0, hA0⟩ hreal A0
    have h1 := logc_F_le P (initState P F A0) hσ _
      (fun i hi => initState_rate P F A0 hum i hi) hB0
    have h2 : (t : ℝ) ≤ m := by exact_mod_cast P.t_le_m
    have : logc F ≤ t * ((P.u : ℝ) * Real.log (3 * Real.exp 1 * m / (P.u : ℝ))) := h1
    exact le_trans this (mul_le_mul_of_nonneg_right h2 hB0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have : logc (∅ : Finset (Fin t → IVec m)) = 0 := by simp [logc]
    rw [this]
    exact mul_nonneg hm0.le hB0

lemma rows_small_u (P : RowProblem m t) (hu : (P.u : ℝ) < (m : ℝ) ^ ((9 : ℝ) / 10))
    (F : Finset (Fin t → IVec m)) (hreal : ∀ A ∈ F, IsRealization P A) :
    logc F ≤ 23 * (m : ℝ) ^ ((39 : ℝ) / 20) := by
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hm1 : (1 : ℝ) ≤ m := by
    have h2 := P.two_le_m
    exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hm910 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ m := by
    calc (m : ℝ) ^ ((9 : ℝ) / 10) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      _ = m := Real.rpow_one _
  have hum : P.u ≤ m := by
    have : (P.u : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have h1 := rows_init_bound P hum F hreal
  have hu0 : (0 : ℝ) < P.u := by linarith
  -- log(3em/u) ≤ log m + 3
  have hlogu : Real.log (3 * Real.exp 1 * m / (P.u : ℝ)) ≤ Real.log m + 3 := by
    have hpos : 0 < 3 * Real.exp 1 * (m : ℝ) / (P.u : ℝ) := by positivity
    have hle : 3 * Real.exp 1 * (m : ℝ) / (P.u : ℝ) ≤ 3 * Real.exp 1 * m := by
      exact div_le_self (by positivity) hu1
    have := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) hm0.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      Real.log_exp] at this
    have h3 : Real.log 3 < 2 := by
      have : Real.log 3 < Real.log (Real.exp 2) := by
        apply Real.log_lt_log (by norm_num)
        have := Real.exp_one_gt_d9
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [h2]
        nlinarith
      rwa [Real.log_exp] at this
    linarith
  have hlogm : Real.log m ≤ 20 * (m : ℝ) ^ ((1 : ℝ) / 20) := by
    have := Real.log_le_rpow_div hm0.le (show (0 : ℝ) < 1 / 20 by norm_num)
    have e : (m : ℝ) ^ ((1 : ℝ) / 20) / (1 / 20) = 20 * (m : ℝ) ^ ((1 : ℝ) / 20) := by ring
    linarith
  have hm120 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 20) := Real.one_le_rpow hm1 (by norm_num)
  have hprod : (m : ℝ) * ((m : ℝ) ^ ((9 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 20)) =
      (m : ℝ) ^ ((39 : ℝ) / 20) := by
    have e1 : (m : ℝ) ^ ((39 : ℝ) / 20) = (m : ℝ) ^ ((1 : ℝ) + ((9 : ℝ) / 10 + (1 : ℝ) / 20)) := by
      norm_num
    rw [e1, Real.rpow_add hm0, Real.rpow_add hm0, Real.rpow_one]
  have hlog0 : 0 ≤ Real.log (3 * Real.exp 1 * m / (P.u : ℝ)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hu0]
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  calc logc F ≤ m * (P.u * Real.log (3 * Real.exp 1 * m / (P.u : ℝ))) := h1
    _ ≤ m * ((m : ℝ) ^ ((9 : ℝ) / 10) * (23 * (m : ℝ) ^ ((1 : ℝ) / 20))) := by
        apply mul_le_mul_of_nonneg_left _ hm0.le
        apply mul_le_mul hu.le _ hlog0 (by positivity)
        linarith
    _ = 23 * ((m : ℝ) * ((m : ℝ) ^ ((9 : ℝ) / 10) * (m : ℝ) ^ ((1 : ℝ) / 20))) := by ring
    _ = 23 * (m : ℝ) ^ ((39 : ℝ) / 20) := by rw [hprod]

end LocalCount.L4
