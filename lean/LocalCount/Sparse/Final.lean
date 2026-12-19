import Mathlib
import LocalCount.Defs
import LocalCount.Sparse.Main

/-!
# Proposition 5.2 (sparse range): assembly

Constant `C = 1000`. For `100 d ≤ n²` the code-length bound of `main_bound` applies; otherwise
`N_H(d) ≤ 2^(n²)` and the right side is at least `n²`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

lemma lg_eq (n d : ℕ) (hn : 0 < n) (hd : 0 < d) :
    Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) = 1 + Real.log ((n : ℝ) ^ 2 / d) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h : Real.exp 1 / ((d : ℝ) / n ^ 2) = Real.exp 1 * ((n : ℝ) ^ 2 / d) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [h, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

lemma sqrt_ratio (n d : ℕ) : Real.sqrt ((d : ℝ) / n ^ 2) = Real.sqrt d / n := by
  rw [Real.sqrt_div (Nat.cast_nonneg d), Real.sqrt_sq (Nat.cast_nonneg n)]

theorem sparse_range_proof :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
      Real.log (max 1 (localCount H d : ℝ)) ≤
        C * d * Real.sqrt ((d : ℝ) / n ^ 2) *
          Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2 := by
  refine ⟨1000, ?_⟩
  intro n hn H d h1 h2
  have hn0 : 0 < n := hn
  have hd0 : 0 < d := by omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  rw [lg_eq n d hn0 hd0, sqrt_ratio]
  have hdn : (d : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h2
  have hLg : 1 ≤ 1 + Real.log ((n : ℝ) ^ 2 / d) := by
    have : 0 ≤ Real.log ((n : ℝ) ^ 2 / d) :=
      Real.log_nonneg ((one_le_div hd').mpr hdn)
    linarith
  by_cases hc : 100 * d ≤ n ^ 2
  · have hn100 : 100 ≤ n := by nlinarith
    have hmain := main_bound H d hn100 h1 hc
    have hq : Real.sqrt d ^ 3 = d * Real.sqrt d := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Real.sq_sqrt (Nat.cast_nonneg d)]
    refine le_trans hmain (le_of_eq ?_)
    rw [hq]
    ring
  · push_neg at hc
    have h3 : localCount H d ≤ 2 ^ (n ^ 2) := by
      unfold localCount
      calc _ ≤ (hadamards n).card := Finset.card_filter_le _ _
        _ ≤ (univ : Finset (SignMatrix n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = 2 ^ (n ^ 2) := by
            rw [Finset.card_univ]
            simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
            rw [← pow_mul, sq]
    have hN : (localCount H d : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) := by exact_mod_cast h3
    have hlogN : Real.log (max 1 (localCount H d : ℝ)) ≤ (n : ℝ) ^ 2 := by
      have hm : max 1 (localCount H d : ℝ) ≤ (2 : ℝ) ^ (n ^ 2) :=
        max_le (one_le_pow₀ (by norm_num)) hN
      calc Real.log (max 1 (localCount H d : ℝ)) ≤ Real.log ((2 : ℝ) ^ (n ^ 2)) :=
            Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hm
        _ = ((n ^ 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
        _ ≤ ((n ^ 2 : ℕ) : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg _)
        _ = (n : ℝ) ^ 2 := by push_cast; ring
    have hc' : (n : ℝ) ^ 2 < 100 * d := by exact_mod_cast hc
    have hsq : (n : ℝ) / 10 ≤ Real.sqrt d := by
      have h4 : ((n : ℝ) / 10) ^ 2 ≤ d := by nlinarith
      calc (n : ℝ) / 10 = Real.sqrt (((n : ℝ) / 10) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt d := Real.sqrt_le_sqrt h4
    have h10 : (1 : ℝ) / 10 ≤ Real.sqrt d / n := by
      rw [le_div_iff₀ hn']; linarith
    have hLg2 : (1 : ℝ) ≤ (1 + Real.log ((n : ℝ) ^ 2 / d)) ^ 2 := one_le_pow₀ hLg
    have e1 : (1000 * (d : ℝ)) * (1 / 10) ≤ 1000 * d * (Real.sqrt d / n) :=
      mul_le_mul_of_nonneg_left h10 (by positivity)
    have e2 : 1000 * (d : ℝ) * (Real.sqrt d / n) * 1 ≤
        1000 * d * (Real.sqrt d / n) * (1 + Real.log ((n : ℝ) ^ 2 / d)) ^ 2 :=
      mul_le_mul_of_nonneg_left hLg2 (by positivity)
    linarith [hlogN, e1, e2, hc']

end Sparse
end LocalCount
