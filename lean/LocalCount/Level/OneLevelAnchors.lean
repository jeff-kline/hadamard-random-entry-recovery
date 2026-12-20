import LocalCount.Level.Defs
import LocalCount.Level.Proofs.Anchors

/-!
# Proposition 3.1, step 3 (round 16, plan item E6): the bound on `|S' \ S|`

From the anchor lemma (`Proofs.anchors_aux`, the proof of Lemma 2.10) with `ε⁻¹ = a⁶`,
`R = 2a²`, `𝔼_μ|J| ≤ 3 e m e^{-a/4}`: the round adds at most `C m a⁻⁴ / log m` rows, for an
absolute constant `C`, whenever `a ≥ 3`.  The constant is `150 e 48¹²`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

lemma key_exp (a : ℝ) (ha : 1 ≤ a) : a ^ 11 * Real.exp (-(a / 4)) ≤ 48 ^ 12 := by
  have h0 : 0 < a := by linarith
  have h1 : 1 + a / 48 ≤ Real.exp (a / 48) := by
    have := Real.add_one_le_exp (a / 48); linarith
  have h2 : (a / 48) ^ 12 ≤ Real.exp (a / 4) := by
    have e : Real.exp (a / 4) = (Real.exp (a / 48)) ^ 12 := by
      rw [← Real.exp_nat_mul]
      congr 1
      first | (push_cast; ring) | ring | (norm_num; ring) | norm_num
    rw [e]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 12
  have h3 : a ^ 12 ≤ 48 ^ 12 * Real.exp (a / 4) := by
    have e : (48 : ℝ) ^ 12 * (a / 48) ^ 12 = a ^ 12 := by
      rw [← mul_pow]; congr 1; ring
    calc a ^ 12 = 48 ^ 12 * (a / 48) ^ 12 := e.symm
      _ ≤ 48 ^ 12 * Real.exp (a / 4) := by gcongr
  have h4 : a ^ 11 ≤ 48 ^ 12 * Real.exp (a / 4) :=
    le_trans (pow_le_pow_right₀ ha (by norm_num)) h3
  rw [Real.exp_neg]
  have hE : 0 < Real.exp (a / 4) := Real.exp_pos _
  rw [← div_eq_mul_inv, div_le_iff₀ hE]
  exact h4

lemma floor_ge_half (x : ℝ) (hx : 1 ≤ x) : 1 ≤ (⌊x⌋₊ : ℝ) ∧ x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have h1 : (1 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h2 : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  have h3 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast h1
  exact ⟨h3, by linarith⟩

lemma log_le_floor (m : ℕ) (hm : 2 ≤ m) :
    1 ≤ (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ∧
      Real.log m ≤ 20 * (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hy : 1 ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hm1 (by norm_num)
  have hlog : Real.log ((m : ℝ) ^ ((1 : ℝ) / 10)) = (1 / 10) * Real.log m :=
    Real.log_rpow hm0 _
  have hly : Real.log ((m : ℝ) ^ ((1 : ℝ) / 10)) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < (m : ℝ) ^ ((1 : ℝ) / 10))
    linarith
  obtain ⟨h1, h2⟩ := floor_ge_half _ hy
  refine ⟨h1, ?_⟩
  rw [hlog] at hly
  linarith

/-- **Step 3 of Proposition 3.1.** There is an absolute constant `C` such that for `a ≥ 3`, every
law with `𝔼|J| ≤ 3 e m e^{-a/4}`, every anchor row family and every start `S`, the
`(2a², μ, a⁻⁶)`-round from `S` adds at most `C m a⁻⁴ / log m` rows. -/
theorem sdiff_bound :
    ∃ C : ℝ, ∀ (m t : ℕ), 2 ≤ m → ∀ (A : Fin t → IVec m) (μ : Law m) (S : Finset (Fin t))
      (a : ℝ), 3 ≤ a → μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) →
      ((round L A (2 * a ^ 2) μ (a ^ (-(6 : ℝ))) S \ S).card : ℝ) ≤
        C * m * a ^ (-(4 : ℝ)) / Real.log m := by
  refine ⟨150 * Real.exp 1 * 48 ^ 12, ?_⟩
  intro m t hm A μ S a ha hmu
  have ha1 : 1 ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have hR2 : 2 ≤ 2 * a ^ 2 := by nlinarith
  have hε0 : 0 < a ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hmain := Proofs.anchors_aux L hm A hR2 μ hε0 S
  refine hmain.trans ?_
  have e6 : a ^ (-(6 : ℝ)) = (a ^ 6)⁻¹ := by
    rw [Real.rpow_neg ha0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have e4 : a ^ (-(4 : ℝ)) = (a ^ 4)⁻¹ := by
    rw [Real.rpow_neg ha0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e6, e4, inv_inv]
  obtain ⟨hf, hlmf⟩ := log_le_floor m hm
  have hm0 : (0 : ℝ) < m := by
    have : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact this
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hil0 : 0 ≤ (Real.log (m : ℝ))⁻¹ := inv_nonneg.mpr hlm.le
  have hil : Real.log (m : ℝ) * (Real.log (m : ℝ))⁻¹ = 1 := mul_inv_cancel₀ hlm.ne'
  have hfpos : (0 : ℝ) < (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by linarith
  -- 1 / f ≤ 20 / log m
  have hinvf : 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ 20 * (Real.log (m : ℝ))⁻¹ := by
    rw [div_le_iff₀ hfpos]
    nlinarith [mul_le_mul_of_nonneg_left hlmf hil0]
  have hlog2 : Real.log (2 * a ^ 2) ≤ 3 * a := by
    have h2 : Real.log (2 * a ^ 2) = Real.log 2 + 2 * Real.log a := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      first | done | (push_cast; ring) | norm_num
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h4 : Real.log a ≤ a - 1 := Real.log_le_sub_one_of_pos ha0
    rw [h2]; linarith
  have hlog0 : 0 ≤ Real.log (2 * a ^ 2) := Real.log_nonneg (by linarith)
  have hB : 10 * Real.log (2 * a ^ 2) / Real.log (m : ℝ) +
      1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ 50 * a * (Real.log (m : ℝ))⁻¹ := by
    have h1 : 10 * Real.log (2 * a ^ 2) * (Real.log (m : ℝ))⁻¹ ≤
        30 * a * (Real.log (m : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) hil0
    have h3 : 0 ≤ (Real.log (m : ℝ))⁻¹ * (a - 1) := mul_nonneg hil0 (by linarith)
    have e : 10 * Real.log (2 * a ^ 2) / Real.log (m : ℝ) =
        10 * Real.log (2 * a ^ 2) * (Real.log (m : ℝ))⁻¹ := div_eq_mul_inv _ _
    rw [e]
    nlinarith
  have hX : 0 ≤ 10 * Real.log (2 * a ^ 2) / Real.log (m : ℝ) +
      1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) :=
    add_nonneg (div_nonneg (by linarith) hlm.le) (div_nonneg zero_le_one hfpos.le)
  have hM : 0 ≤ 3 * Real.exp 1 * (m : ℝ) * Real.exp (-(a / 4)) := by positivity
  have hLHS : a ^ 6 * μ.meanCard * (10 * Real.log (2 * a ^ 2) / Real.log (m : ℝ) +
      1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) ≤
      a ^ 6 * (3 * Real.exp 1 * (m : ℝ) * Real.exp (-(a / 4))) *
        (50 * a * (Real.log (m : ℝ))⁻¹) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmu (by positivity)) hB hX (by positivity)
  have h4 : 0 < a ^ 4 := by positivity
  have hq1 : (a ^ 4)⁻¹ * a ^ 4 = 1 := inv_mul_cancel₀ h4.ne'
  have hq : a ^ 7 * Real.exp (-(a / 4)) ≤ (a ^ 4)⁻¹ * 48 ^ 12 := by
    calc a ^ 7 * Real.exp (-(a / 4)) = (a ^ 4)⁻¹ * a ^ 4 * (a ^ 7 * Real.exp (-(a / 4))) := by
          rw [hq1, one_mul]
      _ = (a ^ 4)⁻¹ * (a ^ 11 * Real.exp (-(a / 4))) := by ring
      _ ≤ (a ^ 4)⁻¹ * 48 ^ 12 := by
          have := key_exp a ha1
          gcongr
  have hfin : a ^ 6 * (3 * Real.exp 1 * (m : ℝ) * Real.exp (-(a / 4))) *
        (50 * a * (Real.log (m : ℝ))⁻¹) ≤
      150 * Real.exp 1 * 48 ^ 12 * (m : ℝ) * (a ^ 4)⁻¹ / Real.log (m : ℝ) := by
    rw [div_eq_mul_inv (150 * Real.exp 1 * 48 ^ 12 * (m : ℝ) * (a ^ 4)⁻¹) (Real.log (m : ℝ))]
    have hc : a ^ 6 * (3 * Real.exp 1 * (m : ℝ) * Real.exp (-(a / 4))) *
        (50 * a * (Real.log (m : ℝ))⁻¹) =
        (150 * Real.exp 1 * (m : ℝ) * (Real.log (m : ℝ))⁻¹) *
          (a ^ 7 * Real.exp (-(a / 4))) := by ring
    rw [hc]
    have hc2 : 150 * Real.exp 1 * 48 ^ 12 * (m : ℝ) * (a ^ 4)⁻¹ * (Real.log (m : ℝ))⁻¹ =
        (150 * Real.exp 1 * (m : ℝ) * (Real.log (m : ℝ))⁻¹) * ((a ^ 4)⁻¹ * 48 ^ 12) := by ring
    rw [hc2]
    apply mul_le_mul_of_nonneg_left hq
    positivity
  exact hLHS.trans hfin

end LocalCount.Level
