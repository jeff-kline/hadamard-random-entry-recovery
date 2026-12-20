import Mathlib

/-!
# Real-variable algebra for Lemma 3.2 (round 14, plan item E5)

Everything here is about real numbers only. `Env` collects the relations between the parameters of
Lemma 3.2 (`w = k u`, `e^a = e m / w`, `c = ⌊e^{a/2}⌋`, `u ≥ m^{9/10}`, `a ≥ 12`). With `y = 1/a`,
each message cost `T2`–`T8` is bounded by `c w (K y)` plus the explicit term `lam * s` of the
correction message `M7`. `final_alg` is the conclusion of the paper: from
`L ≤ P + K y + lam s` with `s = 3 (1 + L) / √a` it derives
`L ≤ (1 + C₃ a^{-1/3}) P + C₃ a^{-1/3}` for `a ≥ a₀`.
-/

open Finset

noncomputable section

namespace LocalCount.Level
namespace Alg

/-! ## Elementary facts -/

lemma exp_ge_half_sq {x : ℝ} (hx : 0 ≤ x) : (1 + x / 2) ^ 2 ≤ Real.exp x := by
  have h1 : x / 2 + 1 ≤ Real.exp (x / 2) := Real.add_one_le_exp _
  have h2 : Real.exp x = Real.exp (x / 2) * Real.exp (x / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : 0 ≤ x / 2 + 1 := by linarith
  have h4 := mul_le_mul h1 h1 h3 (Real.exp_pos (x / 2)).le
  rw [h2]
  nlinarith [h4]

lemma sq_le_four_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 2 ≤ 4 * Real.exp t := by
  have := exp_ge_half_sq ht
  nlinarith [this]

lemma exp_mul_exp_neg (x : ℝ) : Real.exp x * Real.exp (-x) = 1 := by
  rw [← Real.exp_add]; simp

lemma log_le_self {a : ℝ} (ha : 0 < a) : Real.log a ≤ a := by
  linarith [Real.log_le_sub_one_of_pos ha]

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]

lemma two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

/-- `a e^{-t} ≤ K / a` when `a² ≤ K e^t`; here `y = 1/a`. -/
lemma a_mul_exp_neg_le {a y K t : ℝ} (hya : a * y = 1) (hy : 0 < y)
    (hexp : a ^ 2 ≤ K * Real.exp t) : a * Real.exp (-t) ≤ K * y := by
  have hpos := Real.exp_pos (-t)
  have h1 : a ^ 2 * Real.exp (-t) ≤ K * Real.exp t * Real.exp (-t) :=
    mul_le_mul_of_nonneg_right hexp hpos.le
  have h4 : K * Real.exp t * Real.exp (-t) = K := by
    rw [mul_assoc, exp_mul_exp_neg, mul_one]
  have h3 : a ^ 2 * Real.exp (-t) ≤ K := by linarith
  calc a * Real.exp (-t) = (a ^ 2 * Real.exp (-t)) * y := by
        linear_combination (-(a * Real.exp (-t))) * hya
    _ ≤ K * y := mul_le_mul_of_nonneg_right h3 hy.le

/-- `log X ≤ n a` when `X ≤ C a^j e^a`, for `a ≥ 12`, `0 < C ≤ 12` and `j + 2 ≤ n`. -/
lemma log_Xq {a X C : ℝ} {j : ℕ} {n : ℝ} (ha : 12 ≤ a) (hC : 0 < C) (hC12 : C ≤ 12)
    (hX0 : 0 < X) (hX : X ≤ C * a ^ j * Real.exp a) (hn : (j : ℝ) + 2 ≤ n) :
    Real.log X ≤ n * a := by
  have ha0 : 0 < a := by linarith
  have hpj : 0 < a ^ j := pow_pos ha0 j
  have h0 := Real.log_le_log hX0 hX
  rw [Real.log_mul (mul_pos hC hpj).ne' (Real.exp_pos a).ne', Real.log_mul hC.ne' hpj.ne',
    Real.log_pow, Real.log_exp] at h0
  have h1 : Real.log C ≤ C := by linarith [Real.log_le_sub_one_of_pos hC]
  have h2 : Real.log a ≤ a := log_le_self ha0
  have h3 : (j : ℝ) * Real.log a ≤ j * a := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg j)
  have h4 : ((j : ℝ) + 2) * a ≤ n * a := mul_le_mul_of_nonneg_right hn ha0.le
  nlinarith

/-! ## The exponent `-1/3` -/

lemma x_facts {a y x : ℝ} (ha : 1 ≤ a) (hya : a * y = 1) (hx : x = a ^ (-(1 : ℝ) / 3)) :
    0 < x ∧ x ^ 3 = y ∧ y ≤ x ∧ x ≤ 1 := by
  have ha0 : 0 < a := by linarith
  have hy0 : 0 < y := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  have hx0 : 0 < x := by rw [hx]; exact Real.rpow_pos_of_pos ha0 _
  have hx3 : x ^ 3 = y := by
    have h1 : x ^ 3 = a ^ (-(1 : ℝ)) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      congr 1
      norm_num
    rw [h1, Real.rpow_neg_one]
    exact inv_eq_of_mul_eq_one_right hya
  have hy1 : y ≤ 1 := by nlinarith
  have hx1 : x ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h2 : 0 < x ^ 2 + x + 1 := by nlinarith [sq_nonneg x]
    nlinarith [mul_pos (sub_pos.mpr hlt) h2, hx3, hy1]
  refine ⟨hx0, hx3, ?_, hx1⟩
  rw [← hx3]
  nlinarith [mul_nonneg (mul_nonneg hx0.le (sub_nonneg.mpr hx1)) (by linarith : (0 : ℝ) ≤ 1 + x)]

lemma log_div_sqrt_le {a x : ℝ} (ha : 1 ≤ a) (hx : x = a ^ (-(1 : ℝ) / 3)) :
    Real.log a / Real.sqrt a ≤ 6 * x := by
  have ha0 : 0 < a := by linarith
  have h1 : Real.log a ≤ 6 * a ^ ((1 : ℝ) / 6) := by
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ha0 ((1 : ℝ) / 6))
    rw [Real.log_rpow ha0] at h
    linarith
  have h2 : Real.sqrt a = a ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow a
  have h3 : x = a ^ ((1 : ℝ) / 6) / a ^ ((1 : ℝ) / 2) := by
    rw [hx, ← Real.rpow_sub ha0]
    congr 1
    norm_num
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have hne : a ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
  have h4 : x * Real.sqrt a = a ^ ((1 : ℝ) / 6) := by
    rw [h3, h2]
    field_simp
  rw [div_le_iff₀ hs]
  calc Real.log a ≤ 6 * a ^ ((1 : ℝ) / 6) := h1
    _ = 6 * (x * Real.sqrt a) := by rw [h4]
    _ = 6 * x * Real.sqrt a := by ring

lemma beta_eq {a y β : ℝ} (ha : 0 < a) (hya : a * y = 1) (hβ : β = a ^ (-(3 : ℝ))) :
    β = y ^ 3 := by
  have hy' : y = a⁻¹ := (inv_eq_of_mul_eq_one_right hya).symm
  rw [hβ, Real.rpow_neg ha.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hy',
    inv_pow]

lemma pow3_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 12) : y ^ 3 ≤ 1 / 2 := by
  have h2 : y * y ≤ 1 / 12 * y := mul_le_mul_of_nonneg_right h1 h0.le
  have h3 : y * y * y ≤ 1 / 12 * y * y := mul_le_mul_of_nonneg_right h2 h0.le
  nlinarith [h2, h3, h1, h0]

/-! ## The final step and the conclusion -/

lemma final_step {xp P L : ℝ} (hxp0 : 0 ≤ xp) (hxp : xp ≤ 1 / 2) (hP : 0 ≤ P)
    (hL : L ≤ P + xp * (1 + L)) : L ≤ (1 + 2 * xp) * P + 2 * xp := by
  by_contra hlt
  push_neg at hlt
  have h1 : 0 < (1 - xp) * (L - ((1 + 2 * xp) * P + 2 * xp)) :=
    mul_pos (by linarith) (by linarith)
  have h3 : 0 ≤ xp * (1 - 2 * xp) := mul_nonneg hxp0 (by linarith)
  have h2 : 0 ≤ P * (xp * (1 - 2 * xp)) := mul_nonneg hP h3
  nlinarith [h1, h2, h3, hL]

lemma hLw_alg {a w LL L s : ℝ} (ha : 0 < a) (hw : 0 < w) (hL : L = LL / w) (hL0 : 0 ≤ L)
    (hs : s = 3 * (1 + L) / Real.sqrt a) :
    LL ≤ Real.log (1 / Real.exp (-(a / 8))) * w * s ^ 2 := by
  have hlog : Real.log (1 / Real.exp (-(a / 8))) = a / 8 := by
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hwne : w ≠ 0 := hw.ne'
  have hLL : LL = L * w := by
    rw [hL]; field_simp
  have hs2 : s ^ 2 = (3 * (1 + L)) ^ 2 * a⁻¹ := by
    rw [hs, div_pow, Real.sq_sqrt ha.le, div_eq_mul_inv]
  have hainv : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have key : a / 8 * w * ((3 * (1 + L)) ^ 2 * a⁻¹) = 9 / 8 * w * (1 + L) ^ 2 := by
    calc a / 8 * w * ((3 * (1 + L)) ^ 2 * a⁻¹) = (a * a⁻¹) * (w * (3 * (1 + L)) ^ 2 / 8) := by ring
      _ = 9 / 8 * w * (1 + L) ^ 2 := by rw [hainv]; ring
  rw [hlog, hs2, key, hLL]
  nlinarith [mul_nonneg hw.le (sq_nonneg L), mul_nonneg hw.le hL0, hw]

/-! ## The environment -/

structure Env (a w k u m c : ℝ) : Prop where
  ha : 12 ≤ a
  hk : 1 ≤ k
  hu : 1 ≤ u
  hw : w = k * u
  hm : Real.exp a * w = Real.exp 1 * m
  hm2 : 2 ≤ m
  hc1 : 1 ≤ c
  hc2 : c ≤ Real.exp (a / 2)
  hc3 : Real.exp (a / 2) ≤ 2 * c
  hau : a ≤ 2 * u
  hY : a ≤ 1 + Real.log m / 10
  hu9 : m ^ ((9 : ℝ) / 10) ≤ u

variable {a w k u m c y : ℝ}

lemma Env.a_pos (h : Env a w k u m c) : 0 < a := by linarith [h.ha]

lemma Env.c_pos (h : Env a w k u m c) : 0 < c := by linarith [h.hc1]

lemma Env.w_ge (h : Env a w k u m c) : 1 ≤ w := by
  rw [h.hw]; nlinarith [h.hk, h.hu]

lemma Env.w_pos (h : Env a w k u m c) : 0 < w := by linarith [h.w_ge]

lemma Env.m_pos (h : Env a w k u m c) : 0 < m := by linarith [h.hm2]

lemma Env.w_le_m (h : Env a w k u m c) : w ≤ m := by
  have hge : Real.exp 1 ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith [h.ha])
  have h1 : Real.exp 1 * w ≤ Real.exp a * w := mul_le_mul_of_nonneg_right hge h.w_pos.le
  rw [h.hm] at h1
  exact le_of_mul_le_mul_left h1 (Real.exp_pos 1)

lemma Env.m_le_qw (h : Env a w k u m c) : m ≤ Real.exp a * w := by
  have h1 : m ≤ Real.exp 1 * m := by nlinarith [two_le_exp_one, h.m_pos]
  linarith [h.hm]

lemma Env.a_le_2w (h : Env a w k u m c) : a ≤ 2 * w := by
  have h1 := h.hau
  rw [h.hw]
  nlinarith [mul_nonneg (sub_nonneg.mpr h.hk) (by linarith [h.hu] : (0 : ℝ) ≤ u)]

lemma Env.y_pos (h : Env a w k u m c) (hya : a * y = 1) : 0 < y := by
  by_contra hneg
  push_neg at hneg
  nlinarith [h.a_pos]

lemma Env.y_le (h : Env a w k u m c) (hya : a * y = 1) : y ≤ 1 / 12 := by
  have hy := h.y_pos hya
  have : 12 * y ≤ a * y := mul_le_mul_of_nonneg_right h.ha hy.le
  linarith

lemma Env.exp4_le_c (h : Env a w k u m c) : Real.exp (a / 4) ≤ c := by
  have hE : 2 ≤ Real.exp (a / 4) := by
    have : Real.exp 1 ≤ Real.exp (a / 4) := Real.exp_le_exp.mpr (by linarith [h.ha])
    linarith [two_le_exp_one]
  have hsq : Real.exp (a / 2) = Real.exp (a / 4) * Real.exp (a / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 := h.hc3
  nlinarith

lemma Env.s3_le (h : Env a w k u m c) : c * w * Real.exp (-(a / 4)) ≤ m / 2 := by
  have h1 : c * w * Real.exp (-(a / 4)) ≤ w * Real.exp (a / 4) := by
    have h0 : c * w * Real.exp (-(a / 4)) ≤ Real.exp (a / 2) * w * Real.exp (-(a / 4)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.hc2 h.w_pos.le)
        (Real.exp_pos _).le
    have e : Real.exp (a / 2) * Real.exp (-(a / 4)) = Real.exp (a / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    calc c * w * Real.exp (-(a / 4)) ≤ Real.exp (a / 2) * w * Real.exp (-(a / 4)) := h0
      _ = w * (Real.exp (a / 2) * Real.exp (-(a / 4))) := by ring
      _ = w * Real.exp (a / 4) := by rw [e]
  have hB : Real.exp 2 ≤ Real.exp (3 * a / 4) := Real.exp_le_exp.mpr (by linarith [h.ha])
  have hE2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hq : Real.exp a = Real.exp (a / 4) * Real.exp (3 * a / 4) := by
    rw [← Real.exp_add]; congr 1; ring
  have hA := Real.exp_pos (a / 4)
  have h5 : Real.exp (a / 4) * Real.exp 2 ≤ Real.exp (a / 4) * Real.exp (3 * a / 4) :=
    mul_le_mul_of_nonneg_left hB hA.le
  have h6 : 2 * Real.exp 1 ≤ Real.exp 1 * Real.exp 1 := by nlinarith [two_le_exp_one]
  have h7 : Real.exp (a / 4) * (2 * Real.exp 1) ≤ Real.exp (a / 4) * (Real.exp 1 * Real.exp 1) :=
    mul_le_mul_of_nonneg_left h6 hA.le
  have h2 : 2 * Real.exp 1 * Real.exp (a / 4) ≤ Real.exp a := by
    rw [hq]
    rw [hE2] at h5
    nlinarith [h5, h7]
  have h8 : Real.exp 1 * (2 * (Real.exp (a / 4) * w)) ≤ Real.exp 1 * m := by
    calc Real.exp 1 * (2 * (Real.exp (a / 4) * w)) = (2 * Real.exp 1 * Real.exp (a / 4)) * w := by ring
      _ ≤ Real.exp a * w := mul_le_mul_of_nonneg_right h2 h.w_pos.le
      _ = Real.exp 1 * m := h.hm
  have h9 := le_of_mul_le_mul_left h8 (Real.exp_pos 1)
  linarith

/-! ## The message costs -/

lemma T2 (h : Env a w k u m c) (hya : a * y = 1) :
    2 * c * Real.log 2 ≤ c * w * (4 * y) := by
  have hy := h.y_pos hya
  have h1 : 1 ≤ 2 * w * y := by
    have h2 : a * y ≤ 2 * w * y := mul_le_mul_of_nonneg_right h.a_le_2w hy.le
    linarith
  have h3 : 2 * c * Real.log 2 ≤ 2 * c * 1 :=
    mul_le_mul_of_nonneg_left log_two_le_one (by linarith [h.c_pos])
  have h4 : c * 1 ≤ c * (2 * w * y) := mul_le_mul_of_nonneg_left h1 h.c_pos.le
  nlinarith

lemma T3 (h : Env a w k u m c) (hya : a * y = 1) :
    (c * w * Real.exp (-(a / 4))) *
        Real.log (Real.exp 1 * m / (c * w * Real.exp (-(a / 4)))) ≤ c * w * (64 * y) := by
  have hy := h.y_pos hya
  have hs3 : 0 < c * w * Real.exp (-(a / 4)) :=
    mul_pos (mul_pos h.c_pos h.w_pos) (Real.exp_pos _)
  have hlog : Real.log (Real.exp 1 * m / (c * w * Real.exp (-(a / 4)))) ≤ a := by
    have hpos : 0 < Real.exp 1 * m / (c * w * Real.exp (-(a / 4))) :=
      div_pos (mul_pos (Real.exp_pos 1) h.m_pos) hs3
    rw [Real.log_le_iff_le_exp hpos, div_le_iff₀ hs3]
    have h1 : 1 ≤ c * Real.exp (-(a / 4)) := by
      calc (1 : ℝ) = Real.exp (a / 4) * Real.exp (-(a / 4)) := (exp_mul_exp_neg _).symm
        _ ≤ c * Real.exp (-(a / 4)) :=
          mul_le_mul_of_nonneg_right h.exp4_le_c (Real.exp_pos _).le
    have h2 : w ≤ c * w * Real.exp (-(a / 4)) := by
      calc w = 1 * w := (one_mul w).symm
        _ ≤ (c * Real.exp (-(a / 4))) * w := mul_le_mul_of_nonneg_right h1 h.w_pos.le
        _ = c * w * Real.exp (-(a / 4)) := by ring
    calc Real.exp 1 * m = Real.exp a * w := h.hm.symm
      _ ≤ Real.exp a * (c * w * Real.exp (-(a / 4))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos a).le
  have hdecay : a * Real.exp (-(a / 4)) ≤ 64 * y := by
    apply a_mul_exp_neg_le hya hy
    have := sq_le_four_exp (t := a / 4) (by linarith [h.ha])
    nlinarith [this]
  calc (c * w * Real.exp (-(a / 4))) *
        Real.log (Real.exp 1 * m / (c * w * Real.exp (-(a / 4))))
      ≤ (c * w * Real.exp (-(a / 4))) * a := mul_le_mul_of_nonneg_left hlog hs3.le
    _ = c * w * (a * Real.exp (-(a / 4))) := by ring
    _ ≤ c * w * (64 * y) :=
      mul_le_mul_of_nonneg_left hdecay (mul_pos h.c_pos h.w_pos).le

lemma T4 {β : ℝ} (h : Env a w k u m c) (hya : a * y = 1) (hβ : β = y ^ 3) :
    β * c * (w * Real.log (3 * Real.exp 1 * m / w)) ≤ c * w * (2 * y) := by
  have hy := h.y_pos hya
  have hy12 := h.y_le hya
  have hX0 : 0 < 3 * Real.exp 1 * m / w :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) h.m_pos) h.w_pos
  have hX : 3 * Real.exp 1 * m / w ≤ 3 * a ^ 0 * Real.exp a := by
    rw [div_le_iff₀ h.w_pos]
    nlinarith [h.hm]
  have hl := log_Xq (j := 0) (n := 2) h.ha (by norm_num) (by norm_num) hX0 hX (by norm_num)
  have hβ0 : 0 ≤ β := by rw [hβ]; exact pow_nonneg hy.le 3
  have hcw : 0 ≤ c * w := (mul_pos h.c_pos h.w_pos).le
  calc β * c * (w * Real.log (3 * Real.exp 1 * m / w))
      = (β * c * w) * Real.log (3 * Real.exp 1 * m / w) := by ring
    _ ≤ (β * c * w) * (2 * a) :=
        mul_le_mul_of_nonneg_left hl (mul_nonneg (mul_nonneg hβ0 h.c_pos.le) h.w_pos.le)
    _ = c * w * (2 * y ^ 2) := by
        rw [hβ]; linear_combination (2 * c * w * y ^ 2) * hya
    _ ≤ c * w * (2 * y) := by
        refine mul_le_mul_of_nonneg_left ?_ hcw
        nlinarith

lemma T5 {β : ℝ} (h : Env a w k u m c) (hya : a * y = 1) (hβ : β = y ^ 3) :
    c * (k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) ≤
      c * w * (12 * y) := by
  have hy := h.y_pos hya
  have hy12 := h.y_le hya
  have hk0 : 0 < k := by linarith [h.hk]
  have hu0 : 0 < u := by linarith [h.hu]
  have hs5 : 0 < 2 * β * k * u := by
    rw [hβ]
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hy 3)) hk0) hu0
  have hX0 : 0 < 3 * Real.exp 1 * m / (2 * β * k * u) :=
    div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) h.m_pos) hs5
  have hX : 3 * Real.exp 1 * m / (2 * β * k * u) ≤ 3 / 2 * a ^ 3 * Real.exp a := by
    rw [div_le_iff₀ hs5]
    apply le_of_eq
    rw [hβ]
    have hw := h.hw
    linear_combination (-3) * h.hm + (3 * Real.exp a) * hw +
      (-(3 * Real.exp a * k * u) * (1 + a * y + (a * y) ^ 2)) * hya
  have hl := log_Xq (j := 3) (n := 5) h.ha (by norm_num) (by norm_num) hX0 hX (by norm_num)
  have hk_le : k ≤ 2 * w * y := by
    calc k = k * (a * y) := by rw [hya, mul_one]
      _ ≤ k * (2 * u * y) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.hau hy.le) hk0.le
      _ = 2 * w * y := by rw [h.hw]; ring
  have h1 : k * Real.log 2 ≤ k := by
    calc k * Real.log 2 ≤ k * 1 := mul_le_mul_of_nonneg_left log_two_le_one hk0.le
      _ = k := mul_one k
  have h2 : (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u)) ≤
      (2 * β * k * u) * (5 * a) := mul_le_mul_of_nonneg_left hl hs5.le
  have h2' : (2 * β * k * u) * (5 * a) = 10 * y ^ 2 * w := by
    rw [hβ, h.hw]; linear_combination (10 * y ^ 2 * k * u) * hya
  have hy2 : y ^ 2 ≤ y := by nlinarith
  have hfin : k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))
      ≤ 12 * w * y := by
    have h3 := mul_nonneg h.w_pos.le (sub_nonneg.mpr hy2)
    nlinarith [h1, h2, h2', hk_le, h3]
  calc c * (k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u)))
      ≤ c * (12 * w * y) := mul_le_mul_of_nonneg_left hfin h.c_pos.le
    _ = c * w * (12 * y) := by ring

lemma T6 {R c1 : ℝ} (h : Env a w k u m c) (hya : a * y = 1) (hR : R = 2 * a ^ 2)
    (hc1 : 0 ≤ c1) :
    c * (c1 * (w / R) * Real.log (3 * m * R / w)) ≤ c * w * (2 * c1 * y) := by
  have hy := h.y_pos hya
  have ha0 := h.a_pos
  have hR0 : 0 < R := by rw [hR]; exact mul_pos (by norm_num) (pow_pos ha0 2)
  have hX0 : 0 < 3 * m * R / w := div_pos (mul_pos (mul_pos (by norm_num) h.m_pos) hR0) h.w_pos
  have hX : 3 * m * R / w ≤ 6 * a ^ 2 * Real.exp a := by
    rw [div_le_iff₀ h.w_pos, hR]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.m_le_qw) (sq_nonneg a)]
  have hl := log_Xq (j := 2) (n := 4) h.ha (by norm_num) (by norm_num) hX0 hX (by norm_num)
  have hwR : w / R = w * y ^ 2 / 2 := by
    rw [div_eq_iff hR0.ne', hR]
    linear_combination (-(w * (1 + a * y))) * hya
  have hc1w : 0 ≤ c1 * (w / R) := mul_nonneg hc1 (div_nonneg h.w_pos.le hR0.le)
  calc c * (c1 * (w / R) * Real.log (3 * m * R / w))
      ≤ c * (c1 * (w / R) * (4 * a)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hc1w) h.c_pos.le
    _ = c * w * (2 * c1 * y) := by
        rw [hwR]; linear_combination (2 * c * c1 * w * y) * hya

lemma T8A {R c1 : ℝ} (h : Env a w k u m c) (hya : a * y = 1) (hR : R = 2 * a ^ 2)
    (hc1 : 0 ≤ c1) :
    c1 * (w / R ^ 2) * Real.log (3 * m * R ^ 2 / w) ≤ w * (2 * c1 * y) := by
  have hy := h.y_pos hya
  have hy12 := h.y_le hya
  have ha0 := h.a_pos
  have hR0 : 0 < R := by rw [hR]; exact mul_pos (by norm_num) (pow_pos ha0 2)
  have hX0 : 0 < 3 * m * R ^ 2 / w :=
    div_pos (mul_pos (mul_pos (by norm_num) h.m_pos) (pow_pos hR0 2)) h.w_pos
  have hX : 3 * m * R ^ 2 / w ≤ 12 * a ^ 4 * Real.exp a := by
    rw [div_le_iff₀ h.w_pos, hR]
    nlinarith [mul_nonneg (sub_nonneg.mpr h.m_le_qw) (pow_nonneg ha0.le 4)]
  have hl := log_Xq (j := 4) (n := 6) h.ha (by norm_num) (by norm_num) hX0 hX (by norm_num)
  have hwR : w / R ^ 2 = w * y ^ 4 / 4 := by
    rw [div_eq_iff (pow_pos hR0 2).ne', hR]
    linear_combination (-(w * (1 + a * y) * (1 + (a * y) ^ 2))) * hya
  have hc1w : 0 ≤ c1 * (w / R ^ 2) := mul_nonneg hc1 (div_nonneg h.w_pos.le (pow_pos hR0 2).le)
  have hy2 : y * y ≤ 1 * y := mul_le_mul_of_nonneg_right (by linarith) hy.le
  have hy3' : y * y * y ≤ y * y * 1 :=
    mul_le_mul_of_nonneg_left (by linarith : y ≤ 1) (mul_pos hy hy).le
  have hy3 : y ^ 3 ≤ y := by nlinarith [hy2, hy3']
  calc c1 * (w / R ^ 2) * Real.log (3 * m * R ^ 2 / w)
      ≤ c1 * (w / R ^ 2) * (6 * a) := mul_le_mul_of_nonneg_left hl hc1w
    _ = 3 / 2 * c1 * w * y ^ 3 := by
        rw [hwR]; linear_combination (3 / 2 * c1 * w * y ^ 3) * hya
    _ ≤ w * (2 * c1 * y) := by
        nlinarith [mul_nonneg (mul_nonneg hc1 h.w_pos.le) (sub_nonneg.mpr hy3),
          mul_nonneg (mul_nonneg hc1 h.w_pos.le) hy.le]

lemma d0_le_exp {d₀ : ℝ} (h : Env a w k u m c) (hd₀ : d₀ = k * m ^ ((4 : ℝ) / 5)) :
    d₀ ≤ w * Real.exp (-(Real.log m / 10)) := by
  have hm0 := h.m_pos
  have hm9 : m ^ ((9 : ℝ) / 10) = Real.exp (Real.log m * (9 / 10)) :=
    Real.rpow_def_of_pos hm0 _
  have hm4 : m ^ ((4 : ℝ) / 5) = Real.exp (Real.log m * (4 / 5)) :=
    Real.rpow_def_of_pos hm0 _
  have hu9' : Real.exp (Real.log m * (9 / 10)) ≤ u := by rw [← hm9]; exact h.hu9
  have e1 : Real.exp (Real.log m * (4 / 5)) =
      Real.exp (Real.log m * (9 / 10)) * Real.exp (-(Real.log m / 10)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (Real.log m * (4 / 5)) ≤ u * Real.exp (-(Real.log m / 10)) := by
    rw [e1]; exact mul_le_mul_of_nonneg_right hu9' (Real.exp_pos _).le
  rw [hd₀, hm4, h.hw]
  calc k * Real.exp (Real.log m * (4 / 5)) ≤ k * (u * Real.exp (-(Real.log m / 10))) :=
        mul_le_mul_of_nonneg_left e2 (by linarith [h.hk])
    _ = k * u * Real.exp (-(Real.log m / 10)) := by ring

lemma d0_le_w {d₀ : ℝ} (h : Env a w k u m c) (hd₀ : d₀ = k * m ^ ((4 : ℝ) / 5)) : d₀ ≤ w := by
  have h1 := d0_le_exp h hd₀
  have hY0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith [h.hm2])
  have h2 : Real.exp (-(Real.log m / 10)) ≤ 1 := by
    have := Real.exp_le_exp.mpr (show -(Real.log m / 10) ≤ 0 by linarith)
    simpa using this
  calc d₀ ≤ w * Real.exp (-(Real.log m / 10)) := h1
    _ ≤ w * 1 := mul_le_mul_of_nonneg_left h2 h.w_pos.le
    _ = w := mul_one w

lemma T8B {d₀ : ℝ} (h : Env a w k u m c) (hya : a * y = 1)
    (hd₀ : d₀ = k * m ^ ((4 : ℝ) / 5)) :
    d₀ * Real.log (3 * Real.sqrt m) ≤ w * (20 * y) := by
  have hy := h.y_pos hya
  have hm0 := h.m_pos
  have hY0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith [h.hm2])
  have hdle := d0_le_exp h hd₀
  have hsq : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hlg : Real.log (3 * Real.sqrt m) = Real.log 3 + Real.log m / 2 := by
    rw [Real.log_mul (by norm_num) hsq.ne', Real.log_sqrt hm0.le]
  have hlg0 : 0 ≤ Real.log (3 * Real.sqrt m) := by
    rw [hlg]
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    linarith
  have hlg1 : Real.log (3 * Real.sqrt m) ≤ 2 + Real.log m / 2 := by
    rw [hlg]; linarith [log_three_le_two]
  have hz : 0 ≤ Real.log m / 10 := by linarith
  have hexp_z := exp_ge_half_sq hz
  have hnn := exp_mul_exp_neg (Real.log m / 10)
  have hE' := Real.exp_pos (-(Real.log m / 10))
  have hkey : Real.exp (-(Real.log m / 10)) * (1 + Real.log m / 10) ^ 2 ≤ 4 := by
    have h1 : (1 + Real.log m / 10) ^ 2 ≤ 4 * Real.exp (Real.log m / 10) := by
      nlinarith [hexp_z, hz]
    calc Real.exp (-(Real.log m / 10)) * (1 + Real.log m / 10) ^ 2
        ≤ Real.exp (-(Real.log m / 10)) * (4 * Real.exp (Real.log m / 10)) :=
          mul_le_mul_of_nonneg_left h1 hE'.le
      _ = 4 * (Real.exp (Real.log m / 10) * Real.exp (-(Real.log m / 10))) := by ring
      _ = 4 := by rw [hnn]; ring
  have hkey2 : Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) * a ≤ 20 := by
    have ha1 := h.hY
    have hE0 : 0 ≤ Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) :=
      mul_nonneg hE'.le (by linarith)
    have f1 : Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) * a ≤
        Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) * (1 + Real.log m / 10) :=
      mul_le_mul_of_nonneg_left ha1 hE0
    have f2 : 0 ≤ Real.exp (-(Real.log m / 10)) * (1 + Real.log m / 10) :=
      mul_nonneg hE'.le (by linarith)
    nlinarith [f1, f2, hkey]
  have hfin : Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) ≤ 20 * y := by
    calc Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2)
        = (Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2) * a) * y := by
          linear_combination (-(Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2))) * hya
      _ ≤ 20 * y := mul_le_mul_of_nonneg_right hkey2 hy.le
  calc d₀ * Real.log (3 * Real.sqrt m)
      ≤ (w * Real.exp (-(Real.log m / 10))) * Real.log (3 * Real.sqrt m) :=
        mul_le_mul_of_nonneg_right hdle hlg0
    _ ≤ (w * Real.exp (-(Real.log m / 10))) * (2 + Real.log m / 2) :=
        mul_le_mul_of_nonneg_left hlg1 (mul_nonneg h.w_pos.le hE'.le)
    _ = w * (Real.exp (-(Real.log m / 10)) * (2 + Real.log m / 2)) := by ring
    _ ≤ w * (20 * y) := mul_le_mul_of_nonneg_left hfin h.w_pos.le

lemma T8 {R c1 d₀ : ℝ} (h : Env a w k u m c) (hya : a * y = 1) (hR : R = 2 * a ^ 2)
    (hc1 : 0 ≤ c1) (hd₀ : d₀ = k * m ^ ((4 : ℝ) / 5)) :
    c * (c1 * (w / R ^ 2) * Real.log (3 * m * R ^ 2 / w) + d₀ * Real.log (3 * Real.sqrt m)) ≤
      c * w * ((2 * c1 + 20) * y) := by
  have hA := T8A h hya hR hc1
  have hB := T8B h hya hd₀
  calc c * (c1 * (w / R ^ 2) * Real.log (3 * m * R ^ 2 / w) + d₀ * Real.log (3 * Real.sqrt m))
      ≤ c * (w * (2 * c1 * y) + w * (20 * y)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) h.c_pos.le
    _ = c * w * ((2 * c1 + 20) * y) := by ring

lemma T7 {lam δ s n : ℝ} (h : Env a w k u m c) (hya : a * y = 1)
    (hlam : lam = Real.log a) (hδ : δ = Real.exp (-(a / 8)))
    (hn0 : 0 ≤ n) (hn : n ≤ 4 * w) :
    lam * (c * (s * w + δ * w)) +
      c * n * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) ≤
      c * w * (lam * s + 272 * y) := by
  have hy := h.y_pos hya
  have hy12 := h.y_le hya
  have hexp : Real.exp (-lam) = y := by
    rw [hlam, Real.exp_neg, Real.exp_log h.a_pos]
    exact inv_eq_of_mul_eq_one_right hya
  rw [hexp]
  have hq0 : 0 < (1 + y) / (1 - y) := div_pos (by linarith) (by linarith)
  have hq : (1 + y) / (1 - y) ≤ 1 + 4 * y := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - y)]
    nlinarith [mul_nonneg hy.le (by linarith : (0 : ℝ) ≤ 1 / 2 - y)]
  have hlogq : Real.log ((1 + y) / (1 - y)) ≤ 4 * y := by
    have := Real.log_le_sub_one_of_pos hq0
    linarith
  have hcw : 0 ≤ c * w := (mul_pos h.c_pos h.w_pos).le
  have hlam0 : lam ≤ a := by rw [hlam]; exact log_le_self h.a_pos
  have hδ0 : 0 ≤ δ := by rw [hδ]; exact (Real.exp_pos _).le
  have hδy : a * δ ≤ 256 * y := by
    rw [hδ]
    apply a_mul_exp_neg_le hya hy
    have := sq_le_four_exp (t := a / 8) (by linarith [h.ha])
    nlinarith [this]
  have h1 : lam * δ ≤ 256 * y := by
    calc lam * δ ≤ a * δ := mul_le_mul_of_nonneg_right hlam0 hδ0
      _ ≤ 256 * y := hδy
  have h2 : c * n * Real.log ((1 + y) / (1 - y)) ≤ c * w * (16 * y) := by
    calc c * n * Real.log ((1 + y) / (1 - y)) ≤ c * n * (4 * y) :=
          mul_le_mul_of_nonneg_left hlogq (mul_nonneg h.c_pos.le hn0)
      _ ≤ c * (4 * w) * (4 * y) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul_of_nonneg_left hn h.c_pos.le
      _ = c * w * (16 * y) := by ring
  have h3 : lam * (c * (s * w + δ * w)) = c * w * (lam * s) + c * w * (lam * δ) := by ring
  have h4 : c * w * (lam * δ) ≤ c * w * (256 * y) := mul_le_mul_of_nonneg_left h1 hcw
  nlinarith [h2, h3, h4]

/-! ## Facts about `a` -/

lemma a_le_aux {a w k u m : ℝ} (hk : 1 ≤ k) (hu : 1 ≤ u) (hw : w = k * u)
    (hm : Real.exp a * w = Real.exp 1 * m) (hm2 : 2 ≤ m)
    (hu9 : m ^ ((9 : ℝ) / 10) ≤ u) : a ≤ 1 + Real.log m / 10 ∧ a ≤ 2 * u := by
  have hm0 : 0 < m := by linarith
  have hexp9 : m ^ ((9 : ℝ) / 10) = Real.exp (Real.log m * (9 / 10)) :=
    Real.rpow_def_of_pos hm0 _
  have hwu : u ≤ w := by rw [hw]; nlinarith
  have h1 : Real.exp (Real.log m * (9 / 10)) ≤ w := by rw [← hexp9]; exact hu9.trans hwu
  have h2 : Real.exp a * Real.exp (Real.log m * (9 / 10)) ≤ Real.exp a * w :=
    mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
  have h3 : Real.exp 1 * m = Real.exp (1 + Real.log m) := by
    rw [Real.exp_add, Real.exp_log hm0]
  have h4 : Real.exp (a + Real.log m * (9 / 10)) ≤ Real.exp (1 + Real.log m) := by
    rw [Real.exp_add a (Real.log m * (9 / 10)), ← h3, ← hm]
    exact h2
  have h5 := Real.exp_le_exp.mp h4
  have hY0 : 0 ≤ Real.log m := Real.log_nonneg (by linarith)
  have hu' : Real.log m * (9 / 10) + 1 ≤ u := by
    have := Real.add_one_le_exp (Real.log m * (9 / 10))
    have h6 : Real.exp (Real.log m * (9 / 10)) ≤ u := by rw [← hexp9]; exact hu9
    linarith
  constructor
  · linarith
  · linarith

/-! ## The conclusion -/

theorem final_alg (c1 : ℝ) (hc1 : 0 ≤ c1) :
    ∃ a₀ C₃ : ℝ, 12 ≤ a₀ ∧ ∀ (a y x P L lam s : ℝ), a₀ ≤ a → a * y = 1 →
      x = a ^ (-(1 : ℝ) / 3) → 0 ≤ P → 0 ≤ L → lam = Real.log a →
      s = 3 * (1 + L) / Real.sqrt a →
      L ≤ P + (374 + 4 * c1) * y + lam * s →
      L ≤ (1 + C₃ * x) * P + C₃ * x := by
  obtain ⟨C5, hC5⟩ : ∃ C5 : ℝ, C5 = 374 + 4 * c1 + 18 := ⟨_, rfl⟩
  have hC5pos : 0 ≤ C5 := by rw [hC5]; linarith
  have hC5cube : 0 ≤ C5 ^ 3 := pow_nonneg hC5pos 3
  refine ⟨12 + 8 * C5 ^ 3, 2 * C5, by linarith, ?_⟩
  intro a y x P L lam s ha hya hx hP hL hlam hs hmain
  have ha12 : 12 ≤ a := by linarith
  have ha1 : 1 ≤ a := by linarith
  obtain ⟨hx0, hx3, hyx, hx1⟩ := x_facts ha1 hya hx
  have hy0 : 0 < y := by rw [← hx3]; exact pow_pos hx0 3
  have hlogs : lam * s ≤ 18 * x * (1 + L) := by
    have h1 := log_div_sqrt_le ha1 hx
    have hs0 : 0 ≤ 3 * (1 + L) := by linarith
    calc lam * s = 3 * (1 + L) * (Real.log a / Real.sqrt a) := by rw [hlam, hs]; ring
      _ ≤ 3 * (1 + L) * (6 * x) := mul_le_mul_of_nonneg_left h1 hs0
      _ = 18 * x * (1 + L) := by ring
  obtain ⟨xp, hxp⟩ : ∃ xp : ℝ, xp = C5 * x := ⟨_, rfl⟩
  have hxp0 : 0 ≤ xp := by rw [hxp]; exact mul_nonneg hC5pos hx0.le
  have hcube : xp ^ 3 ≤ 1 / 8 := by
    have h1 : 8 * C5 ^ 3 * y ≤ a * y := mul_le_mul_of_nonneg_right (by linarith) hy0.le
    have h2 : xp ^ 3 = C5 ^ 3 * y := by rw [hxp, ← hx3]; ring
    rw [h2]
    nlinarith [h1, hya]
  have hxp_le : xp ≤ 1 / 2 := by
    by_contra hlt
    push_neg at hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (by nlinarith [sq_nonneg xp] : 0 < xp ^ 2 + xp / 2 + 1 / 4),
      hcube]
  have hK : 0 ≤ 374 + 4 * c1 := by linarith
  have e1 : (374 + 4 * c1) * y ≤ (374 + 4 * c1) * x := mul_le_mul_of_nonneg_left hyx hK
  have e2 : 0 ≤ (374 + 4 * c1) * x * L := mul_nonneg (mul_nonneg hK hx0.le) hL
  have hL' : L ≤ P + xp * (1 + L) := by
    rw [hxp, hC5]
    nlinarith [e1, e2, hlogs, hmain]
  have := final_step hxp0 hxp_le hP hL'
  have e : (1 + 2 * C5 * x) * P + 2 * C5 * x = (1 + 2 * xp) * P + 2 * xp := by
    rw [hxp]; ring
  rw [e]
  exact this

end Alg
end LocalCount.Level
