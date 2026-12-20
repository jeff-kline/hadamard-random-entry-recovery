import LocalCount.Defs
import LocalCount.L1.Sampling
import LocalCount.L1.Prediction
import LocalCount.L1.AllTargets

/-!
# Numeric and counting facts for Corollary 1.10 (strategy-free)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Adaptive

lemma numeric_large {n : ℕ} (hn : 10000 ≤ n) :
    4 * Real.log n ^ 2 + 2 * Real.log 2 * Real.log n ≤ n := by
  have hx : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0 : ℝ) ≤ n := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt n := ⟨_, rfl⟩
  have hs2 : s ^ 2 = n := by rw [hs]; exact Real.sq_sqrt hx0
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have hs100 : 100 ≤ s := by
    by_contra h; push_neg at h; nlinarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.sqrt s := ⟨_, rfl⟩
  have hy2 : y ^ 2 = s := by rw [hy]; exact Real.sq_sqrt hs0
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.sqrt_nonneg _
  have hy1 : 1 ≤ y := by
    by_contra h; push_neg at h; nlinarith
  have hxy : (n : ℝ) = y ^ 4 := by rw [← hs2, ← hy2]; ring
  have hlog : Real.log n = 4 * Real.log y := by
    rw [hxy, Real.log_pow]; norm_num
  have hly : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlogle : Real.log n ≤ 4 * y := by linarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : Real.log n ^ 2 ≤ 16 * s := by
    nlinarith
  have hys : y ≤ s := by nlinarith
  have h2 : 2 * Real.log 2 * Real.log n ≤ 8 * s := by
    have : Real.log 2 * Real.log n ≤ 1 * (4 * y) :=
      mul_le_mul hl2 hlogle hlogn0 (by norm_num)
    nlinarith
  nlinarith

/-- `n²` times the tail: the sum of `(1-p)^{d(H,Y)}` over the other Hadamard matrices is at most
`1/2` for `p = (2C+1)/log n`, once `n ≥ 10000` and `p ≤ 1`. -/
theorem sum_half {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 10000 ≤ n) {H : SignMatrix n}
    (hH : IsHadamard H) (hlog : 2 * C + 1 ≤ Real.log n) :
    ∑ Y ∈ (hadamards n).erase H, (1 - (2 * C + 1) / Real.log n) ^ hdist H Y ≤ 1 / 2 := by
  have hC0 := L1.C_nonneg hC
  have hn2 : 2 ≤ n := by omega
  have hnpos : (0 : ℝ) < n := by
    have : (10000 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log n := ⟨_, rfl⟩
  have hLpos : 0 < L := by
    rw [hL]; exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [← hL] at hlog ⊢
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (2 * C + 1) / L := ⟨_, rfl⟩
  rw [← hp]
  have hp1 : p ≤ 1 := by rw [hp, div_le_one hLpos]; exact hlog
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hq : 2 * C / Real.log n ≤ p := by
    rw [← hL, hp]
    exact div_le_div_of_nonneg_right (by linarith) hLpos.le
  have hb := L1.exp_sum_bound hC hn2 hH hq (K := 1) zero_le_one
    (fun Y => (1 - p) ^ hdist H Y)
    (fun Y _ _ => by
      have h1 : 1 - p ≤ Real.exp (-p) := Real.one_sub_le_exp_neg p
      have h2 : (1 - p) ^ (hdist H Y) ≤ (Real.exp (-p)) ^ (hdist H Y) :=
        pow_le_pow_left₀ (by linarith) h1 _
      have h3 : (Real.exp (-p)) ^ (hdist H Y) = Real.exp (-(p * hdist H Y)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [mul_one]
      exact h2.trans h3.le)
  refine le_trans hb ?_
  -- n^2 exp(-(p n / 2)) ≤ 1/2
  have hnum := numeric_large hn
  rw [← hL] at hnum
  have hpL : 1 ≤ p * L := by
    rw [hp, div_mul_cancel₀ _ hLpos.ne']; linarith
  have hexp : 2 * L + Real.log 2 ≤ p * n / 2 := by
    have h1 : (2 * L + Real.log 2) * (2 * L) ≤ n := by nlinarith
    have h2 : (2 * L + Real.log 2) ≤ n / (2 * L) := by
      rw [le_div_iff₀ (by positivity)]; exact h1
    have h3 : (n : ℝ) / (2 * L) ≤ p * n / 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hn2e : (n : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [hL, show 2 * Real.log n = Real.log n + Real.log n by ring, Real.exp_add,
      Real.exp_log hnpos]; ring
  have h2log : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  calc (n : ℝ) ^ 2 * Real.exp (-(p * n / 2)) * 1
      ≤ Real.exp (2 * L) * Real.exp (-(2 * L + Real.log 2)) * 1 := by
        rw [hn2e]
        apply mul_le_mul_of_nonneg_right _ zero_le_one
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        exact Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by
        rw [← Real.exp_add, show 2 * L + -(2 * L + Real.log 2) = -Real.log 2 by ring, h2log]
        ring

lemma rounds_bound {n : ℕ} (hn : 2 ≤ n) :
    (((Nat.log 2 n + 2) ^ 2 : ℕ) : ℝ) ≤ (3 / Real.log 2) ^ 2 * Real.log n ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
  have h1 : (Nat.log 2 n : ℝ) ≤ Real.log n / Real.log 2 := Real.natLog_le_logb n 2
  have h2 : (2 : ℝ) ≤ 2 * (Real.log n / Real.log 2) := by
    have : (1 : ℝ) ≤ Real.log n / Real.log 2 := by
      rw [le_div_iff₀ hl2]; linarith
    linarith
  have h3 : (Nat.log 2 n : ℝ) + 2 ≤ 3 / Real.log 2 * Real.log n := by
    have : 3 / Real.log 2 * Real.log n = 3 * (Real.log n / Real.log 2) := by ring
    rw [this]; linarith
  push_cast
  calc ((Nat.log 2 n : ℝ) + 2) ^ 2 ≤ (3 / Real.log 2 * Real.log n) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h3 2
    _ = (3 / Real.log 2) ^ 2 * Real.log n ^ 2 := by ring

end Adaptive
end LocalCount
