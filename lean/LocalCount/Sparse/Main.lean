import Mathlib
import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.Sparse.Chernoff
import LocalCount.Sparse.Guess
import LocalCount.Sparse.Binom
import LocalCount.Sparse.Pass
import LocalCount.Sparse.Arith
import LocalCount.Sparse.Code

/-!
# Proposition 5.2: the main bound for `100 d ≤ n²`
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

/-- Size of the box of codes. -/
theorem boxF_card_le {n : ℕ} (hn : 0 < n) (s T kP kB : ℕ) (hT : 1 ≤ T) (hTn : T ≤ n)
    (aP aB : ℝ) (haP0 : 0 < aP) (haB0 : 0 < aB) (hkP : (kP : ℝ) ≤ aP) (hkB : (kB : ℝ) ≤ aB)
    (hPs : aP ≤ (s : ℝ) * n) (hBn : aB ≤ (n : ℝ) * n) :
    ((boxF n s T kP kB).card : ℝ) ≤
      Real.exp ((T : ℝ) * (1 + Real.log ((n : ℝ) / T)) + 2 * ((s : ℝ) * Real.log n)
        + 2 * (aP * (1 + Real.log (((s : ℝ) * n) / aP)))
        + 2 * (aB * (1 + Real.log (((n : ℝ) * n) / aB)))) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hc1 : ((univ : Finset (Fin n)).card : ℝ) = n := by simp
  have hc2 : ((univ : Finset (Fin s × Fin n)).card : ℝ) = (s : ℝ) * n := by simp
  have hc3 : ((univ : Finset (Cell n)).card : ℝ) = (n : ℝ) * n := by simp
  have cH := capSets_card_le (univ : Finset (Fin n)) T (T : ℝ) hT' le_rfl
    (by rw [hc1]; exact_mod_cast hTn)
  rw [hc1] at cH
  have cP := capSets_card_le (univ : Finset (Fin s × Fin n)) kP aP haP0 hkP (by rw [hc2]; exact hPs)
  rw [hc2] at cP
  have cB := capSets_card_le (univ : Finset (Cell n)) kB aB haB0 hkB (by rw [hc3]; exact hBn)
  rw [hc3] at cB
  have hcard : ((boxF n s T kP kB).card : ℝ)
      = ((capSets (univ : Finset (Fin n)) T).card : ℝ) *
        (((n : ℝ) ^ s) * (((n : ℝ) ^ s) *
        (((capSets (univ : Finset (Fin s × Fin n)) kP).card : ℝ) *
        (((capSets (univ : Finset (Fin s × Fin n)) kP).card : ℝ) *
        (((capSets (univ : Finset (Cell n)) kB).card : ℝ) *
          ((capSets (univ : Finset (Cell n)) kB).card : ℝ)))))) := by
    simp only [boxF, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring
  have hns : (n : ℝ) ^ s = Real.exp ((s : ℝ) * Real.log n) := by
    rw [Real.exp_natCast_mul, Real.exp_log hn']
  rw [hcard, hns]
  have hle : ((capSets (univ : Finset (Fin n)) T).card : ℝ) *
        (Real.exp ((s : ℝ) * Real.log n) * (Real.exp ((s : ℝ) * Real.log n) *
        (((capSets (univ : Finset (Fin s × Fin n)) kP).card : ℝ) *
        (((capSets (univ : Finset (Fin s × Fin n)) kP).card : ℝ) *
        (((capSets (univ : Finset (Cell n)) kB).card : ℝ) *
          ((capSets (univ : Finset (Cell n)) kB).card : ℝ))))))
      ≤ Real.exp ((T : ℝ) * (1 + Real.log ((n : ℝ) / T))) *
        (Real.exp ((s : ℝ) * Real.log n) * (Real.exp ((s : ℝ) * Real.log n) *
        (Real.exp (aP * (1 + Real.log (((s : ℝ) * n) / aP))) *
        (Real.exp (aP * (1 + Real.log (((s : ℝ) * n) / aP))) *
        (Real.exp (aB * (1 + Real.log (((n : ℝ) * n) / aB))) *
          Real.exp (aB * (1 + Real.log (((n : ℝ) * n) / aB)))))))) := by
    gcongr
  refine le_trans hle (le_of_eq ?_)
  simp only [← Real.exp_add]
  congr 1
  ring

theorem main_bound {n : ℕ} (H : SignMatrix n) (d : ℕ) (hn : 100 ≤ n) (h1 : n ≤ d)
    (h2 : 100 * d ≤ n ^ 2) :
    Real.log (max 1 (localCount H d : ℝ)) ≤
      1000 * ((Real.sqrt d) ^ 3 * (1 + Real.log ((n : ℝ) ^ 2 / d)) ^ 2 / n) := by
  have hn0 : 0 < n := by omega
  have hd1 : 1 ≤ d := by omega
  have hnR : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h1R : (n : ℝ) ≤ d := by exact_mod_cast h1
  have h2R : 100 * (d : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
  have hn' : (0 : ℝ) < n := by linarith
  have hdR : (0 : ℝ) < d := by linarith
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt d := ⟨_, rfl⟩
  have hqD : q ^ 2 = (d : ℝ) := by rw [hq]; exact Real.sq_sqrt hdR.le
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hq1 : 1 ≤ q := by nlinarith
  have hq10 : q ≤ n / 10 := by
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (sub_pos.mpr hcon) (show 0 < q + n / 10 by linarith)]
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = ⌈q⌉₊ := ⟨_, rfl⟩
  have hTq : q ≤ T := by rw [hT]; exact Nat.le_ceil q
  have hTq2 : (T : ℝ) < q + 1 := by rw [hT]; exact Nat.ceil_lt_add_one hq0
  have hT1R : (1 : ℝ) ≤ T := le_trans hq1 hTq
  have hT1 : 1 ≤ T := by exact_mod_cast hT1R
  have hTd : d ≤ T * T := by
    have h3 := mul_self_le_mul_self hq0 hTq
    have : (d : ℝ) ≤ (T : ℝ) * T := by nlinarith [hqD]
    exact_mod_cast this
  have hTn : T ≤ n := by
    have : (T : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hT2 : (T : ℝ) ≤ 2 * q := by linarith
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + Real.log ((n : ℝ) ^ 2 / d) := ⟨_, rfl⟩
  have hlog0 : 0 ≤ Real.log ((n : ℝ) ^ 2 / d) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hdR]
    nlinarith
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = ⌈32 * (T : ℝ) * L⌉₊ := ⟨_, rfl⟩
  have hsR : 32 * (T : ℝ) * L ≤ s := by rw [hs]; exact Nat.le_ceil _
  have hsR2 : (s : ℝ) < 32 * (T : ℝ) * L + 1 := by
    rw [hs]; exact Nat.ceil_lt_add_one (by positivity)
  have hTL : (1 : ℝ) ≤ (T : ℝ) * L := by nlinarith
  have hs1R : (1 : ℝ) ≤ s := by linarith
  have hs1 : 1 ≤ s := by exact_mod_cast hs1R
  have hTLq : (T : ℝ) * L ≤ 2 * q * L := mul_le_mul_of_nonneg_right hT2 hLpos.le
  have hs66 : (s : ℝ) ≤ 66 * q * L := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have herr : Real.exp (-((s : ℝ) / (16 * T))) ≤ ((d : ℝ) / (n : ℝ) ^ 2) ^ 2 := by
    have hsT : 2 * L ≤ (s : ℝ) / (16 * T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hy : 0 < (n : ℝ) ^ 2 / d := by positivity
    have hlogle : 2 * Real.log ((n : ℝ) ^ 2 / d) ≤ (s : ℝ) / (16 * T) := by
      rw [hL] at hsT; linarith
    calc Real.exp (-((s : ℝ) / (16 * T))) ≤ Real.exp (-(2 * Real.log ((n : ℝ) ^ 2 / d))) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (((n : ℝ) ^ 2 / d) ^ 2)⁻¹ := exp_neg_two_log _ hy
      _ = ((d : ℝ) / (n : ℝ) ^ 2) ^ 2 := by
          rw [← inv_pow, inv_div]
  have hsR0 : (0 : ℝ) < s := by linarith
  have haP0 : 0 < 4 * (s : ℝ) * d / n := by positivity
  have haB0 : 0 < 8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2 := by positivity
  have hPs : 4 * (s : ℝ) * d / n ≤ (s : ℝ) * n := by
    rw [div_le_iff₀ hn']
    nlinarith [mul_nonneg hsR0.le (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ 2 - 100 * d)]
  have hBn : 8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2 ≤ (n : ℝ) * n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul h2R h2R (by positivity) (by positivity), mul_pos hdR hdR]
  have hcount := count_le_box hn0 H d s T hd1 hs1 hT1 hTd herr
  have hbox := boxF_card_le hn0 s T ⌊4 * (s : ℝ) * d / n⌋₊ ⌊8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2⌋₊
    hT1 hTn (4 * (s : ℝ) * d / n) (8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2) haP0 haB0
    (Nat.floor_le haP0.le) (Nat.floor_le haB0.le) hPs hBn
  have htot := total_le (n : ℝ) (d : ℝ) q (T : ℝ) (s : ℝ) L hnR h1R h2R hq0 hqD hT1R hT2 hs1R
    hs66 hL
  have hsqrt : (Real.sqrt d) = q := hq.symm
  rw [hsqrt]
  have hpos : 0 ≤ 1000 * (q ^ 3 * L ^ 2 / n) := by positivity
  by_cases hN : localCount H d = 0
  · rw [hN]
    simp only [Nat.cast_zero]
    rw [show (max 1 (0 : ℝ)) = 1 by norm_num, Real.log_one]
    rw [← hL]
    exact hpos
  · have hN1 : (1 : ℝ) ≤ localCount H d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN
    rw [max_eq_right hN1, ← hL]
    have hNpos : (0 : ℝ) < localCount H d := by linarith
    rw [Real.log_le_iff_le_exp hNpos]
    have hc : (localCount H d : ℝ) ≤
        ((boxF n s T ⌊4 * (s : ℝ) * d / n⌋₊ ⌊8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2⌋₊).card : ℝ) := by
      exact_mod_cast hcount
    refine le_trans hc (le_trans hbox ?_)
    exact Real.exp_le_exp.mpr htot

end Sparse
end LocalCount
