import Mathlib

/-!
# Proposition 3.1, Hk bound: the arithmetic of the refinement cost (round 16)

The cost of the subfamily refinement (paper section 3.4) is at most
`k log(2t+2) + k (m / m^{4/5}) (ν_m + log (1/ε))` with `ν_m = C m^{2/5} log^4(3m)`,
`ε = a^{-6}`.  Divided by `w = k u ≥ k m^{9/10}` and multiplied by `a ≤ 1 + (log m)/10` this is
bounded by an absolute constant.  We prove the multiplied form.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

theorem cost_arith (Cn : ℝ) (hCn : 0 ≤ Cn) :
    ∃ C6 : ℝ, 0 < C6 ∧ ∀ (m t u k : ℕ) (a : ℝ), 2 ≤ m → t ≤ m →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ u → 1 ≤ k → 3 ≤ a → a ≤ 1 + Real.log m / 10 →
      (k : ℝ) * Real.log (2 * ((t : ℝ) + 1)) +
        k * ((m : ℝ) / (m : ℝ) ^ ((4 : ℝ) / 5) *
          (Cn * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4 + 6 * Real.log a)) ≤
      C6 * (k * u) / a := by
  refine ⟨34 ^ 5 * (Cn + 9), by positivity, ?_⟩
  intro m t u k a hm ht hu hk ha haz
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = Real.log m / 10 := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; exact div_nonneg hlogm0 (by norm_num)
  have h10z : 10 * z = Real.log m := by rw [hz]; ring
  rw [← hz] at haz
  have hrp : ∀ r : ℝ, (m : ℝ) ^ r = Real.exp (10 * z * r) := by
    intro r
    rw [Real.rpow_def_of_pos hm0, h10z]
  have h9 : (m : ℝ) ^ ((9 : ℝ) / 10) = Real.exp (9 * z) := by
    rw [hrp]; congr 1; ring
  have h4 : (m : ℝ) ^ ((4 : ℝ) / 5) = Real.exp (8 * z) := by
    rw [hrp]; congr 1; ring
  have h2 : (m : ℝ) ^ ((2 : ℝ) / 5) = Real.exp (4 * z) := by
    rw [hrp]; congr 1; ring
  have hmE : Real.exp (10 * z) = m := by rw [h10z, Real.exp_log hm0]
  have hdiv : (m : ℝ) / (m : ℝ) ^ ((4 : ℝ) / 5) = Real.exp (2 * z) := by
    rw [h4, div_eq_iff (Real.exp_pos _).ne', ← Real.exp_add]
    have : 2 * z + 8 * z = 10 * z := by ring
    rw [this, hmE]
  rw [hdiv, h2]
  rw [h9] at hu
  -- logs
  have hlog3a : 1 < Real.log 3 := by
    have h := Real.exp_one_lt_d9
    have h3 : Real.exp 1 < 3 := by norm_num at h; linarith
    exact (Real.lt_log_iff_exp_lt (by norm_num)).2 h3
  have hlog3b : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hlog4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.log (3 * (m : ℝ)) := ⟨_, rfl⟩
  rw [← hq]
  have hq' : q = Real.log 3 + 10 * z := by
    rw [hq, Real.log_mul (by norm_num) hm0.ne', h10z]
  have hq1 : 1 ≤ q := by rw [hq']; linarith
  have hq0 : 0 ≤ q := by linarith
  have hqle : q ≤ 34 * (1 + 3 / 5 * z) := by rw [hq']; linarith
  have hkey : q ^ 5 ≤ 34 ^ 5 * Real.exp (3 * z) := by
    have h1 : 1 + 3 / 5 * z ≤ Real.exp (3 / 5 * z) := by
      have := Real.add_one_le_exp (3 / 5 * z); linarith
    have h2' : (1 + 3 / 5 * z) ^ 5 ≤ Real.exp (3 * z) := by
      have e : Real.exp (3 * z) = (Real.exp (3 / 5 * z)) ^ 5 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [e]
      exact pow_le_pow_left₀ (by positivity) h1 5
    calc q ^ 5 ≤ (34 * (1 + 3 / 5 * z)) ^ 5 := pow_le_pow_left₀ (by linarith) hqle 5
      _ = 34 ^ 5 * (1 + 3 / 5 * z) ^ 5 := by rw [mul_pow]
      _ ≤ 34 ^ 5 * Real.exp (3 * z) := by gcongr
  have hat : a ≤ q := by rw [hq']; linarith
  have hloga : Real.log a ≤ q := by
    have := Real.log_le_sub_one_of_pos ha0; linarith
  have hloga0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hlogt : Real.log (2 * ((t : ℝ) + 1)) ≤ 3 * q := by
    have ht' : (t : ℝ) ≤ m := by exact_mod_cast ht
    have h1 : 2 * ((t : ℝ) + 1) ≤ 4 * m := by linarith
    have h2 : Real.log (2 * ((t : ℝ) + 1)) ≤ Real.log (4 * m) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) hm0.ne'] at h2
    linarith
  have hlogt0 : 0 ≤ Real.log (2 * ((t : ℝ) + 1)) :=
    Real.log_nonneg (by have : (0 : ℝ) ≤ t := Nat.cast_nonneg _; linarith)
  -- the main bound
  have e1 : Real.exp (2 * z) * Real.exp (4 * z) = Real.exp (6 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e9 : Real.exp (6 * z) * Real.exp (3 * z) = Real.exp (9 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have e5 : Real.exp (2 * z) * Real.exp (3 * z) = Real.exp (5 * z) := by
    rw [← Real.exp_add]; congr 1; ring
  have E3 : Real.exp (3 * z) ≤ Real.exp (9 * z) := Real.exp_le_exp.2 (by linarith)
  have E5 : Real.exp (5 * z) ≤ Real.exp (9 * z) := Real.exp_le_exp.2 (by linarith)
  have q2 : q ^ 2 ≤ q ^ 5 := pow_le_pow_right₀ hq1 (by norm_num)
  have t1 : 3 * q ^ 2 ≤ 3 * (34 ^ 5 * Real.exp (9 * z)) := by linarith
  have t2 : Cn * Real.exp (6 * z) * q ^ 5 ≤ Cn * 34 ^ 5 * Real.exp (9 * z) := by
    calc Cn * Real.exp (6 * z) * q ^ 5 ≤ Cn * Real.exp (6 * z) * (34 ^ 5 * Real.exp (3 * z)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = Cn * 34 ^ 5 * (Real.exp (6 * z) * Real.exp (3 * z)) := by ring
      _ = Cn * 34 ^ 5 * Real.exp (9 * z) := by rw [e9]
  have t3 : 6 * Real.exp (2 * z) * q ^ 2 ≤ 6 * 34 ^ 5 * Real.exp (9 * z) := by
    calc 6 * Real.exp (2 * z) * q ^ 2 ≤ 6 * Real.exp (2 * z) * (34 ^ 5 * Real.exp (3 * z)) :=
          mul_le_mul_of_nonneg_left (q2.trans hkey) (by positivity)
      _ = 6 * 34 ^ 5 * (Real.exp (2 * z) * Real.exp (3 * z)) := by ring
      _ = 6 * 34 ^ 5 * Real.exp (5 * z) := by rw [e5]
      _ ≤ 6 * 34 ^ 5 * Real.exp (9 * z) := by gcongr
  have hA : (3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q)) * q ≤
      34 ^ 5 * (Cn + 9) * Real.exp (9 * z) := by
    have eq : (3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q)) * q =
        3 * q ^ 2 + Cn * (Real.exp (2 * z) * Real.exp (4 * z)) * q ^ 5 +
          6 * Real.exp (2 * z) * q ^ 2 := by ring
    rw [eq, e1]
    nlinarith
  -- assemble
  have hBq : Real.log (2 * ((t : ℝ) + 1)) + Real.exp (2 * z) *
        (Cn * Real.exp (4 * z) * q ^ 4 + 6 * Real.log a) ≤
      3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q) := by
    have : Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * Real.log a) ≤
        Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      linarith
    linarith
  have hBa : (Real.log (2 * ((t : ℝ) + 1)) + Real.exp (2 * z) *
        (Cn * Real.exp (4 * z) * q ^ 4 + 6 * Real.log a)) * a ≤
      34 ^ 5 * (Cn + 9) * Real.exp (9 * z) := by
    have hB0 : 0 ≤ 3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q) := by
      positivity
    calc _ ≤ (3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q)) * a :=
          mul_le_mul_of_nonneg_right hBq ha0.le
      _ ≤ (3 * q + Real.exp (2 * z) * (Cn * Real.exp (4 * z) * q ^ 4 + 6 * q)) * q :=
          mul_le_mul_of_nonneg_left hat hB0
      _ ≤ _ := hA
  rw [le_div_iff₀ ha0]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hC0 : (0 : ℝ) ≤ 34 ^ 5 * (Cn + 9) := by positivity
  calc ((k : ℝ) * Real.log (2 * ((t : ℝ) + 1)) + k * (Real.exp (2 * z) *
          (Cn * Real.exp (4 * z) * q ^ 4 + 6 * Real.log a))) * a
      = k * ((Real.log (2 * ((t : ℝ) + 1)) + Real.exp (2 * z) *
          (Cn * Real.exp (4 * z) * q ^ 4 + 6 * Real.log a)) * a) := by ring
    _ ≤ k * (34 ^ 5 * (Cn + 9) * Real.exp (9 * z)) := mul_le_mul_of_nonneg_left hBa hk0
    _ ≤ k * (34 ^ 5 * (Cn + 9) * u) := by
        apply mul_le_mul_of_nonneg_left _ hk0
        exact mul_le_mul_of_nonneg_left hu hC0
    _ = 34 ^ 5 * (Cn + 9) * (k * u) := by ring

end LocalCount.Level
