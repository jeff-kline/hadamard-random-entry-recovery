import Mathlib

/-!
# Real-variable inequalities for Proposition 5.2
-/

open Finset

noncomputable section

namespace LocalCount
namespace Sparse

/-- `d log(e n² / d)` dominates `n log (e n)`. -/
lemma key_arith (N D : ℝ) (hN : 1 ≤ N) (h1 : N ≤ D) (h2 : D ≤ N ^ 2) :
    N * (1 + Real.log N) ≤ 2 * D * (1 + Real.log (N ^ 2 / D)) := by
  have hN0 : 0 < N := by linarith
  have hD0 : 0 < D := by linarith
  have hL0 : 0 ≤ Real.log (N ^ 2 / D) := Real.log_nonneg ((one_le_div hD0).mpr h2)
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hu : 0 < D / N := div_pos hD0 hN0
  by_cases hc : 1 + Real.log N ≤ D / N
  · have hc' : (1 + Real.log N) * N ≤ D := (le_div_iff₀ hN0).mp hc
    have a3 : 0 ≤ D * Real.log (N ^ 2 / D) := mul_nonneg hD0.le hL0
    nlinarith [a3]
  · push_neg at hc
    have hlog : Real.log (N ^ 2 / D) = Real.log N - Real.log (D / N) := by
      rw [← Real.log_div hN0.ne' hu.ne']
      congr 1
      first | (field_simp; done) | (field_simp; ring)
    have hy0 : 0 < 1 + Real.log N := by linarith
    have hly : Real.log (1 + Real.log N) ≤ (1 + Real.log N) / 2 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < (1 + Real.log N) / 2 by linarith)
      have h2' := Real.log_div hy0.ne' (show (2 : ℝ) ≠ 0 by norm_num)
      have h3 := Real.log_two_lt_d9
      linarith
    have hlu : Real.log (D / N) ≤ Real.log (1 + Real.log N) := Real.log_le_log hu hc.le
    have hL2 : (1 + Real.log N) / 2 ≤ 1 + Real.log (N ^ 2 / D) := by
      rw [hlog]; linarith
    have a1 : 0 ≤ (D - N) * (1 + Real.log N) := mul_nonneg (by linarith) hy0.le
    have a2 : 0 ≤ D * (1 + Real.log (N ^ 2 / D) - (1 + Real.log N) / 2) :=
      mul_nonneg hD0.le (by linarith)
    nlinarith [a1, a2]

lemma exp_neg_two_log (y : ℝ) (hy : 0 < y) : Real.exp (-(2 * Real.log y)) = (y ^ 2)⁻¹ := by
  have h : Real.exp (2 * Real.log y) = y ^ 2 := by
    rw [show 2 * Real.log y = Real.log y + Real.log y by ring, Real.exp_add, Real.exp_log hy]
    ring
  rw [Real.exp_neg, h]

/-- The total code length is `O(d √δ L²)`, in the variables `q = √d`, `L`. -/
lemma total_le (n D q T s L : ℝ) (hn : 100 ≤ n) (h1 : n ≤ D) (h2 : 100 * D ≤ n ^ 2)
    (hq0 : 0 ≤ q) (hqD : q ^ 2 = D) (hT1 : 1 ≤ T) (hT2 : T ≤ 2 * q)
    (hs1 : 1 ≤ s) (hs2 : s ≤ 66 * q * L) (hL : L = 1 + Real.log (n ^ 2 / D)) :
    T * (1 + Real.log (n / T)) + 2 * (s * Real.log n)
      + 2 * ((4 * s * D / n) * (1 + Real.log ((s * n) / (4 * s * D / n))))
      + 2 * ((8 * D ^ 2 / n ^ 2) * (1 + Real.log ((n * n) / (8 * D ^ 2 / n ^ 2))))
      ≤ 1000 * (q ^ 3 * L ^ 2 / n) := by
  have hn0 : 0 < n := by linarith
  have hD0 : 0 < D := by linarith
  have hs0 : 0 < s := by linarith
  have hT0 : 0 < T := by linarith
  have hy : 0 < n ^ 2 / D := by positivity
  have hLog0 : 0 ≤ Real.log (n ^ 2 / D) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hD0]
    nlinarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hLpos : 0 < L := by linarith
  have hs0' : s ≠ 0 := hs0.ne'
  have hD0' : D ≠ 0 := hD0.ne'
  have hn0' : n ≠ 0 := hn0.ne'
  have hT0' : T ≠ 0 := hT0.ne'
  have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hq_le : q ≤ n / 10 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (sub_pos.mpr hcon) (show 0 < q + n / 10 by linarith)]
  -- key inequality
  have hkey := key_arith n D (by linarith) h1 (by nlinarith)
  rw [← hL] at hkey
  -- S1
  have S1 : T * (1 + Real.log (n / T)) ≤ T * (1 + Real.log n) := by
    refine mul_le_mul_of_nonneg_left ?_ hT0.le
    have : Real.log (n / T) = Real.log n - Real.log T := Real.log_div hn0.ne' hT0.ne'
    have : 0 ≤ Real.log T := Real.log_nonneg hT1
    linarith
  -- S2
  have heq2 : (s * n) / (4 * s * D / n) = (n ^ 2 / D) / 4 := by
    first | (field_simp; done) | (field_simp; ring)
  have S2 : Real.log ((s * n) / (4 * s * D / n)) ≤ Real.log (n ^ 2 / D) := by
    rw [heq2]
    apply Real.log_le_log (by positivity)
    linarith
  have haP : 0 ≤ 4 * s * D / n := by positivity
  have S2' : (4 * s * D / n) * (1 + Real.log ((s * n) / (4 * s * D / n)))
      ≤ (4 * s * D / n) * L := by
    refine mul_le_mul_of_nonneg_left ?_ haP
    rw [hL]; linarith
  -- S3
  have heq3 : (n * n) / (8 * D ^ 2 / n ^ 2) = (n ^ 2 / D) ^ 2 / 8 := by
    first | (field_simp; done) | (field_simp; ring)
  have S3 : Real.log ((n * n) / (8 * D ^ 2 / n ^ 2)) ≤ 2 * Real.log (n ^ 2 / D) := by
    rw [heq3]
    have : Real.log ((n ^ 2 / D) ^ 2) = 2 * Real.log (n ^ 2 / D) := by
      rw [Real.log_pow]; norm_num
    rw [← this]
    apply Real.log_le_log (by positivity)
    have : 0 < (n ^ 2 / D) ^ 2 := by positivity
    linarith
  have haB : 0 ≤ 8 * D ^ 2 / n ^ 2 := by positivity
  have S3' : (8 * D ^ 2 / n ^ 2) * (1 + Real.log ((n * n) / (8 * D ^ 2 / n ^ 2)))
      ≤ (8 * D ^ 2 / n ^ 2) * (2 * L) := by
    refine mul_le_mul_of_nonneg_left ?_ haB
    rw [hL]; linarith
  -- multiply by n
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have f1 : T * (1 + Real.log n) * n ≤ 4 * q ^ 3 * L := by
    calc T * (1 + Real.log n) * n = T * (n * (1 + Real.log n)) := by ring
      _ ≤ (2 * q) * (2 * D * L) :=
          mul_le_mul hT2 hkey (mul_nonneg hn0.le (by linarith)) (by positivity)
      _ = 4 * q ^ 3 * L := by rw [← hqD]; ring
  have f2 : 2 * (s * Real.log n) * n ≤ 264 * q ^ 3 * L ^ 2 := by
    have h1' : Real.log n ≤ 1 + Real.log n := by linarith
    calc 2 * (s * Real.log n) * n ≤ 2 * (s * (n * (1 + Real.log n))) := by
          have : s * Real.log n * n ≤ s * (n * (1 + Real.log n)) := by
            have h3 : Real.log n * n ≤ n * (1 + Real.log n) := by nlinarith
            calc s * Real.log n * n = s * (Real.log n * n) := by ring
              _ ≤ s * (n * (1 + Real.log n)) := mul_le_mul_of_nonneg_left h3 hs0.le
          linarith
      _ ≤ 2 * (s * (2 * D * L)) := by
          have : s * (n * (1 + Real.log n)) ≤ s * (2 * D * L) :=
            mul_le_mul_of_nonneg_left hkey hs0.le
          linarith
      _ ≤ 2 * ((66 * q * L) * (2 * D * L)) := by
          have : s * (2 * D * L) ≤ (66 * q * L) * (2 * D * L) :=
            mul_le_mul_of_nonneg_right hs2 (by positivity)
          linarith
      _ = 264 * q ^ 3 * L ^ 2 := by rw [← hqD]; ring
  have f3 : 2 * ((4 * s * D / n) * L) * n ≤ 528 * q ^ 3 * L ^ 2 := by
    have : 2 * ((4 * s * D / n) * L) * n = 8 * s * D * L := by
      first | (field_simp; done) | (field_simp; ring)
    rw [this]
    calc 8 * s * D * L = 8 * (s * (D * L)) := by ring
      _ ≤ 8 * ((66 * q * L) * (D * L)) :=
          by
            have : s * (D * L) ≤ (66 * q * L) * (D * L) :=
              mul_le_mul_of_nonneg_right hs2 (by positivity)
            linarith
      _ = 528 * q ^ 3 * L ^ 2 := by rw [← hqD]; ring
  have f4 : 2 * ((8 * D ^ 2 / n ^ 2) * (2 * L)) * n ≤ 4 * q ^ 3 * L ^ 2 := by
    have : 2 * ((8 * D ^ 2 / n ^ 2) * (2 * L)) * n = 32 * D ^ 2 * L / n := by
      first | (field_simp; done) | (field_simp; ring)
    rw [this, div_le_iff₀ hn0]
    -- 32 D^2 L ≤ 4 q^3 L^2 n, with D = q^2, q ≤ n/10 (so n q^3 ≥ 10 q^4)
    have hq4 : q ^ 4 * 10 ≤ q ^ 3 * n := by
      have : q * 10 ≤ n := by linarith
      calc q ^ 4 * 10 = q ^ 3 * (q * 10) := by ring
        _ ≤ q ^ 3 * n := mul_le_mul_of_nonneg_left this hq3
    have hD2 : D ^ 2 = q ^ 4 := by rw [← hqD]; ring
    rw [hD2]
    have hL0 : 0 ≤ L := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hq4 hL0,
      mul_nonneg (mul_nonneg hq3 hn0.le) hL0,
      mul_nonneg (mul_nonneg (mul_nonneg hq3 hn0.le) hL0) (show 0 ≤ L - 1 by linarith)]
  -- combine
  have hsum : (T * (1 + Real.log (n / T)) + 2 * (s * Real.log n)
      + 2 * ((4 * s * D / n) * (1 + Real.log ((s * n) / (4 * s * D / n))))
      + 2 * ((8 * D ^ 2 / n ^ 2) * (1 + Real.log ((n * n) / (8 * D ^ 2 / n ^ 2))))) * n
      ≤ 1000 * (q ^ 3 * L ^ 2) := by
    have hb1 : T * (1 + Real.log (n / T)) * n ≤ T * (1 + Real.log n) * n :=
      mul_le_mul_of_nonneg_right S1 hn0.le
    have hb2 : 2 * ((4 * s * D / n) * (1 + Real.log ((s * n) / (4 * s * D / n)))) * n
        ≤ 2 * ((4 * s * D / n) * L) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have hb3 : 2 * ((8 * D ^ 2 / n ^ 2) * (1 + Real.log ((n * n) / (8 * D ^ 2 / n ^ 2)))) * n
        ≤ 2 * ((8 * D ^ 2 / n ^ 2) * (2 * L)) * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have hqL : 0 ≤ q ^ 3 * L := by positivity
    have hqL2 : q ^ 3 * L ≤ q ^ 3 * L ^ 2 := by
      have : L ≤ L ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this hq3
    nlinarith [hb1, hb2, hb3, f1, f2, f3, f4, hqL, hqL2, mul_nonneg hq3 (sq_nonneg L)]
  rw [mul_div_assoc', le_div_iff₀ hn0]
  exact hsum

end Sparse
end LocalCount
