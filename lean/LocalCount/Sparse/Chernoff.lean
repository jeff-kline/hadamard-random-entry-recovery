import Mathlib

/-!
# Counting Chernoff bound (Proposition 5.2, sampling step)

Everything is finite counting over sequences `J : Fin s → Fin n`; no measure theory.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

/-- Sum over sequences of a product of coordinate functions. -/
lemma sum_seq_prod {n : ℕ} (s : ℕ) (g : Fin n → ℝ) :
    ∑ J : Fin s → Fin n, ∏ k, g (J k) = (∑ j, g j) ^ s := by
  rw [Finset.sum_pow', Fintype.piFinset_univ]

/-- Marginal of one coordinate: `∑_J g(J k) = (∑ g) n^(s-1)`. -/
lemma sum_seq_coord {n : ℕ} (s : ℕ) (g : Fin n → ℝ) (k : Fin s) :
    ∑ J : Fin s → Fin n, g (J k) = (∑ j, g j) * (n : ℝ) ^ (s - 1) := by
  have h := Finset.sum_prod_piFinset (ι := Fin s) (Finset.univ : Finset (Fin n))
    (fun k' j => if k' = k then g j else 1)
  rw [Fintype.piFinset_univ] at h
  have h1 : ∀ J : Fin s → Fin n, ∏ k', (if k' = k then g (J k') else 1) = g (J k) := by
    intro J
    simp
  have h2 : ∀ k' : Fin s, ∑ j : Fin n, (if k' = k then g j else (1 : ℝ))
      = if k' = k then ∑ j, g j else (n : ℝ) := by
    intro k'
    by_cases hk : k' = k
    · simp [hk]
    · simp [hk]
  simp only [h1, h2] at h
  rw [h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
  have h3 : ∏ x ∈ Finset.univ.erase k, (if x = k then ∑ j, g j else (n : ℝ)) = (n : ℝ) ^ (s - 1) := by
    have hh : ∀ x ∈ Finset.univ.erase k, (if x = k then ∑ j, g j else (n : ℝ)) = n :=
      fun x hx => if_neg (Finset.ne_of_mem_erase hx)
    rw [Finset.prod_congr rfl hh, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k)]
    simp
  rw [h3]
  simp

/-- Counting Chernoff bound. -/
lemma chernoff_count {n : ℕ} (s : ℕ) (f : Fin n → ℝ) (μ lam V t : ℝ)
    (hlam : 0 ≤ lam)
    (hmean : ∑ j, (f j - μ) = 0)
    (hbd : ∀ j, lam * |f j - μ| ≤ 1)
    (hvar : ∑ j, (f j - μ) ^ 2 ≤ n * V) :
    ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)).card : ℝ)
      ≤ (n : ℝ) ^ s * Real.exp (-(lam * s * t) + s * (lam ^ 2 * V)) := by
  have hterm : ∀ j, Real.exp (lam * (f j - μ)) ≤
      1 + lam * (f j - μ) + lam ^ 2 * (f j - μ) ^ 2 := by
    intro j
    have h1 : |lam * (f j - μ)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hlam]; exact hbd j
    have h2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h1)).2
    have h3 : (lam * (f j - μ)) ^ 2 = lam ^ 2 * (f j - μ) ^ 2 := by ring
    linarith
  have hsum : ∑ j, Real.exp (lam * (f j - μ)) ≤ n * Real.exp (lam ^ 2 * V) := by
    calc ∑ j, Real.exp (lam * (f j - μ))
        ≤ ∑ j, (1 + lam * (f j - μ) + lam ^ 2 * (f j - μ) ^ 2) :=
          Finset.sum_le_sum (fun j _ => hterm j)
      _ = n + lam * ∑ j, (f j - μ) + lam ^ 2 * ∑ j, (f j - μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum]
          simp
      _ ≤ n + 0 + lam ^ 2 * (n * V) := by
          rw [hmean]
          have := mul_le_mul_of_nonneg_left hvar (sq_nonneg lam)
          linarith
      _ = n * (1 + lam ^ 2 * V) := by ring
      _ ≤ n * Real.exp (lam ^ 2 * V) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
          linarith [Real.add_one_le_exp (lam ^ 2 * V)]
  have hS : ∑ J : Fin s → Fin n, Real.exp (lam * ∑ k, (f (J k) - μ))
      = (∑ j, Real.exp (lam * (f j - μ))) ^ s := by
    rw [← sum_seq_prod s (fun j => Real.exp (lam * (f j - μ)))]
    refine Finset.sum_congr rfl (fun J _ => ?_)
    rw [Finset.mul_sum, Real.exp_sum]
  have hcard : ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)).card : ℝ)
      ≤ ∑ J : Fin s → Fin n, Real.exp (lam * ∑ k, (f (J k) - μ)) * Real.exp (-(lam * s * t)) := by
    calc ((Finset.univ.filter fun J : Fin s → Fin n =>
            (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)).card : ℝ)
        = ∑ J ∈ Finset.univ.filter (fun J : Fin s → Fin n =>
            (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)), (1 : ℝ) := by simp
      _ ≤ ∑ J ∈ Finset.univ.filter (fun J : Fin s → Fin n =>
            (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)),
            Real.exp (lam * ∑ k, (f (J k) - μ)) * Real.exp (-(lam * s * t)) := by
          refine Finset.sum_le_sum (fun J hJ => ?_)
          have hle := (Finset.mem_filter.mp hJ).2
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have : 0 ≤ lam * (∑ k, (f (J k) - μ) - s * t) := mul_nonneg hlam (by linarith)
          nlinarith [this]
      _ ≤ ∑ J : Fin s → Fin n, Real.exp (lam * ∑ k, (f (J k) - μ)) * Real.exp (-(lam * s * t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)
  calc ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)).card : ℝ)
      ≤ ∑ J : Fin s → Fin n, Real.exp (lam * ∑ k, (f (J k) - μ)) * Real.exp (-(lam * s * t)) :=
        hcard
    _ = (∑ j, Real.exp (lam * (f j - μ))) ^ s * Real.exp (-(lam * s * t)) := by
        rw [← Finset.sum_mul, hS]
    _ ≤ ((n : ℝ) * Real.exp (lam ^ 2 * V)) ^ s * Real.exp (-(lam * s * t)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        exact pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => (Real.exp_pos _).le)) hsum s
    _ = (n : ℝ) ^ s * Real.exp (-(lam * s * t) + s * (lam ^ 2 * V)) := by
        rw [mul_pow, ← Real.exp_natCast_mul, Real.exp_add]
        ring


/-- Two-sided version: the absolute deviation is large. -/
lemma chernoff_abs {n : ℕ} (s : ℕ) (f : Fin n → ℝ) (μ lam V t : ℝ)
    (hlam : 0 ≤ lam)
    (hmean : ∑ j, (f j - μ) = 0)
    (hbd : ∀ j, lam * |f j - μ| ≤ 1)
    (hvar : ∑ j, (f j - μ) ^ 2 ≤ n * V) :
    ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ |∑ k, (f (J k) - μ)|).card : ℝ)
      ≤ 2 * ((n : ℝ) ^ s * Real.exp (-(lam * s * t) + s * (lam ^ 2 * V))) := by
  have hA := chernoff_count s f μ lam V t hlam hmean hbd hvar
  have hneg : ∀ j, -f j - -μ = -(f j - μ) := by intro j; ring
  have hB : ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (-f (J k) - -μ)).card : ℝ)
      ≤ (n : ℝ) ^ s * Real.exp (-(lam * s * t) + s * (lam ^ 2 * V)) :=
    chernoff_count s (fun j => -f j) (-μ) lam V t hlam
      (by
        show ∑ j, (-f j - -μ) = 0
        simp only [hneg, Finset.sum_neg_distrib, hmean, neg_zero])
      (by
        intro j
        show lam * |-f j - -μ| ≤ 1
        rw [hneg, abs_neg]; exact hbd j)
      (by
        show ∑ j, (-f j - -μ) ^ 2 ≤ n * V
        simp only [hneg, neg_sq]; exact hvar)
  have hsub : (Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ |∑ k, (f (J k) - μ)|) ⊆
      (Finset.univ.filter fun J : Fin s → Fin n => (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)) ∪
      (Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (-f (J k) - -μ)) := by
    intro J hJ
    have hJ' := (Finset.mem_filter.mp hJ).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_abs'.mp hJ' with h | h
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      simp only [hneg, Finset.sum_neg_distrib]
      linarith
    · left
      exact ⟨Finset.mem_univ _, h⟩
  have hc := Finset.card_le_card hsub
  have hc2 := Finset.card_union_le
    (Finset.univ.filter fun J : Fin s → Fin n => (s : ℝ) * t ≤ ∑ k, (f (J k) - μ))
    (Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (-f (J k) - -μ))
  have hc3 : ((Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ |∑ k, (f (J k) - μ)|).card : ℝ) ≤
      (Finset.univ.filter fun J : Fin s → Fin n => (s : ℝ) * t ≤ ∑ k, (f (J k) - μ)).card +
      (Finset.univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * t ≤ ∑ k, (-f (J k) - -μ)).card := by
    exact_mod_cast hc.trans hc2
  linarith

/-- Markov-type selection: if two nonnegative costs have small total, some sequence has both
costs below their thresholds. -/
lemma exists_good_seq {n : ℕ} (hn : 0 < n) (s : ℕ) (c1 c2 : (Fin s → Fin n) → ℝ)
    (h1 : ∀ J, 0 ≤ c1 J) (h2 : ∀ J, 0 ≤ c2 J) (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs1 : ∑ J, c1 J ≤ (n : ℝ) ^ s * A / 4) (hs2 : ∑ J, c2 J ≤ (n : ℝ) ^ s * B / 4) :
    ∃ J, c1 J ≤ A ∧ c2 J ≤ B := by
  by_contra hcon
  push_neg at hcon
  have hne : (Finset.univ : Finset (Fin s → Fin n)).Nonempty :=
    ⟨fun _ => ⟨0, hn⟩, Finset.mem_univ _⟩
  have hlt : ∀ J : Fin s → Fin n, (1 : ℝ) < c1 J / A + c2 J / B := by
    intro J
    by_cases hJ : c1 J ≤ A
    · have hB' := hcon J hJ
      have : 1 < c2 J / B := by rw [lt_div_iff₀ hB]; linarith
      have : 0 ≤ c1 J / A := div_nonneg (h1 J) hA.le
      linarith
    · push_neg at hJ
      have : 1 < c1 J / A := by rw [lt_div_iff₀ hA]; linarith
      have : 0 ≤ c2 J / B := div_nonneg (h2 J) hB.le
      linarith
  have hcardn : (∑ J : Fin s → Fin n, (1 : ℝ)) = (n : ℝ) ^ s := by simp
  have h3 : ∑ J : Fin s → Fin n, (1 : ℝ) < ∑ J : Fin s → Fin n, (c1 J / A + c2 J / B) :=
    Finset.sum_lt_sum_of_nonempty hne (fun J _ => hlt J)
  have h4 : ∑ J : Fin s → Fin n, (c1 J / A + c2 J / B)
      = (∑ J, c1 J) / A + (∑ J, c2 J) / B := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
  have h5 : (∑ J, c1 J) / A ≤ (n : ℝ) ^ s / 4 := by
    rw [div_le_iff₀ hA]; linarith
  have h6 : (∑ J, c2 J) / B ≤ (n : ℝ) ^ s / 4 := by
    rw [div_le_iff₀ hB]; linarith
  have hpos : (0 : ℝ) < (n : ℝ) ^ s := pow_pos (Nat.cast_pos.mpr hn) s
  linarith

end Sparse
end LocalCount
