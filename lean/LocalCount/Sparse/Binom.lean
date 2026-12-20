import Mathlib

/-!
# Counting small subsets (Proposition 5.2, code length)

`#{X ⊆ U : |X| ≤ k} ≤ exp (a (1 + log (|U| / a)))` for any real `a ≥ k`, `0 < a ≤ |U|`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

/-- Subsets of `U` of cardinality at most `k`. -/
def capSets {α : Type*} (U : Finset α) (k : ℕ) : Finset (Finset α) :=
  U.powerset.filter fun X => X.card ≤ k

lemma capSets_card_le {α : Type*} (U : Finset α) (k : ℕ) (a : ℝ) (ha0 : 0 < a)
    (hka : (k : ℝ) ≤ a) (haU : a ≤ (U.card : ℝ)) :
    ((capSets U k).card : ℝ) ≤ Real.exp (a * (1 + Real.log ((U.card : ℝ) / a))) := by
  have hm : (0 : ℝ) < (U.card : ℝ) := lt_of_lt_of_le ha0 haU
  have hm0 : (U.card : ℝ) ≠ 0 := hm.ne'
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a / (U.card : ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact div_pos ha0 hm
  have hx1 : x ≤ 1 := by rw [hx]; exact (div_le_one hm).mpr haU
  have hgen : ∑ X ∈ U.powerset, x ^ X.card = (1 + x) ^ U.card := by
    have h := Finset.prod_one_add (s := U) (f := fun _ => x)
    simp only [Finset.prod_const] at h
    exact h.symm
  have h1 : (1 + x) ^ U.card ≤ Real.exp a := by
    calc (1 + x) ^ U.card ≤ (Real.exp x) ^ U.card :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) _
      _ = Real.exp ((U.card : ℝ) * x) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp a := by
          rw [hx]
          congr 1
          field_simp
  have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
  have h2 : ∀ X ∈ capSets U k, Real.exp (a * Real.log x) ≤ x ^ X.card := by
    intro X hX
    have hXk : X.card ≤ k := (Finset.mem_filter.mp hX).2
    have hXa : (X.card : ℝ) ≤ a := le_trans (by exact_mod_cast hXk) hka
    have hpow : x ^ X.card = Real.exp ((X.card : ℝ) * Real.log x) := by
      rw [Real.exp_natCast_mul, Real.exp_log hx0]
    rw [hpow]
    apply Real.exp_le_exp.mpr
    nlinarith [hlog, hXa]
  have h3 : ((capSets U k).card : ℝ) * Real.exp (a * Real.log x) ≤ (1 + x) ^ U.card := by
    calc ((capSets U k).card : ℝ) * Real.exp (a * Real.log x)
        = ∑ X ∈ capSets U k, Real.exp (a * Real.log x) := by simp
      _ ≤ ∑ X ∈ capSets U k, x ^ X.card := Finset.sum_le_sum (fun X hX => h2 X hX)
      _ ≤ ∑ X ∈ U.powerset, x ^ X.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun X _ _ => (pow_pos hx0 _).le)
      _ = (1 + x) ^ U.card := hgen
  have h4 : ((capSets U k).card : ℝ) ≤ Real.exp a / Real.exp (a * Real.log x) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (h3.trans h1)
  have h5 : a - a * Real.log x = a * (1 + Real.log ((U.card : ℝ) / a)) := by
    rw [hx, Real.log_div ha0.ne' hm0, Real.log_div hm0 ha0.ne']
    ring
  calc ((capSets U k).card : ℝ) ≤ Real.exp a / Real.exp (a * Real.log x) := h4
    _ = Real.exp (a - a * Real.log x) := (Real.exp_sub _ _).symm
    _ = Real.exp (a * (1 + Real.log ((U.card : ℝ) / a))) := by rw [h5]

end Sparse
end LocalCount
