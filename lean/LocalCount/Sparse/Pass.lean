import Mathlib
import LocalCount.Defs
import LocalCount.Sparse.Chernoff
import LocalCount.Sparse.Guess

/-!
# One decoding pass (Proposition 5.2)

A pass reconstructs a target matrix `X` row by row from a reference `R1`, the sampled rows
`J` (given as changes from a base `R0`), and the list of error positions of the sampled rule.
Passes are used on `Y` (rows) and on `Yᵀ` (columns).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

/-- Number of entries of row `i` where `X` differs from `R`. -/
def rowCh {n : ℕ} (X R : SignMatrix n) (i : Fin n) : ℕ :=
  (univ.filter fun c => X i c ≠ R i c).card

/-- Positions `(k, c)` in the sampled rows where `X` differs from `R0`. -/
def PP {n s : ℕ} (J : Fin s → Fin n) (X R0 : SignMatrix n) : Finset (Fin s × Fin n) :=
  univ.filter fun q => X (J q.1) q.2 ≠ R0 (J q.1) q.2

/-- Error positions of the sampled rule, outside the rows in `skip`. -/
def EE {n s : ℕ} (J : Fin s → Fin n) (X R1 : SignMatrix n) (skip : Finset (Fin n)) :
    Finset (Cell n) :=
  univ.filter fun p => p.1 ∉ skip ∧ guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2

/-- The sampled rows rebuilt from the base `R0` and the change list `P`. -/
def rowsFrom {n s : ℕ} (R0 : SignMatrix n) (J : Fin s → Fin n)
    (P : Finset (Fin s × Fin n)) (k : Fin s) (c : Fin n) : Bool :=
  if (k, c) ∈ P then !(R0 (J k) c) else R0 (J k) c

/-- One decoding pass. -/
def stepDec {n s : ℕ} (R0 R1 : SignMatrix n) (J : Fin s → Fin n)
    (P : Finset (Fin s × Fin n)) (E : Finset (Cell n)) (skip : Finset (Fin n))
    (i c : Fin n) : Bool :=
  if i ∈ skip then R1 i c
  else if (i, c) ∈ E then !(guess J i (rowsFrom R0 J P) (R1 i) c)
  else guess J i (rowsFrom R0 J P) (R1 i) c

lemma not_eq_of_ne {a b : Bool} (h : a ≠ b) : (!a) = b := by
  revert h; cases a <;> cases b <;> simp

lemma rowsFrom_PP {n s : ℕ} (R0 X : SignMatrix n) (J : Fin s → Fin n) :
    rowsFrom R0 J (PP J X R0) = fun k => X (J k) := by
  funext k c
  unfold rowsFrom PP
  by_cases h : X (J k) c ≠ R0 (J k) c
  · have hm : (k, c) ∈ (univ.filter fun q : Fin s × Fin n => X (J q.1) q.2 ≠ R0 (J q.1) q.2) := by
      rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩
    rw [if_pos hm]
    exact not_eq_of_ne (Ne.symm h)
  · have hm : (k, c) ∉ (univ.filter fun q : Fin s × Fin n => X (J q.1) q.2 ≠ R0 (J q.1) q.2) := by
      rw [Finset.mem_filter]; exact fun hh => h hh.2
    rw [if_neg hm]
    push_neg at h
    exact h.symm

lemma stepDec_eq {n s : ℕ} (R0 R1 X : SignMatrix n) (J : Fin s → Fin n)
    (skip : Finset (Fin n)) (i c : Fin n) :
    stepDec R0 R1 J (PP J X R0) (EE J X R1 skip) skip i c = if i ∈ skip then R1 i c else X i c := by
  unfold stepDec
  rw [rowsFrom_PP]
  by_cases hi : i ∈ skip
  · rw [if_pos hi, if_pos hi]
  · rw [if_neg hi, if_neg hi]
    by_cases hE : guess J i (fun k => X (J k)) (R1 i) c ≠ X i c
    · have hm : (i, c) ∈ EE J X R1 skip := by
        unfold EE
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, hi, hE⟩
      rw [if_pos hm]
      exact not_eq_of_ne hE
    · have hm : (i, c) ∉ EE J X R1 skip := by
        unfold EE
        rw [Finset.mem_filter]
        exact fun hh => hE hh.2.2
      rw [if_neg hm]
      push_neg at hE
      exact hE

lemma card_PP {n s : ℕ} (J : Fin s → Fin n) (X R0 : SignMatrix n) :
    (PP J X R0).card = ∑ k, rowCh X R0 (J k) := by
  unfold PP
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold rowCh
  rw [Finset.card_filter]

lemma sum_rowCh_eq {n : ℕ} (X R : SignMatrix n) :
    ∑ i, rowCh X R i = (univ.filter fun p : Cell n => X p.1 p.2 ≠ R p.1 p.2).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold rowCh
  rw [Finset.card_filter]

lemma sum_rowCh_transpose {n : ℕ} (X R : SignMatrix n) :
    ∑ c, rowCh (fun a b => X b a) (fun a b => R b a) c = ∑ t, rowCh X R t := by
  unfold rowCh
  simp only [Finset.card_filter]
  exact Finset.sum_comm

/-- Expected size of the change list (sum over sampled sequences). -/
lemma sum_PP_le {n : ℕ} (hn : 0 < n) (s : ℕ) (hs : 1 ≤ s) (X R0 : SignMatrix n) (D : ℝ)
    (hD : ((∑ i, rowCh X R0 i : ℕ) : ℝ) ≤ D) :
    ∑ J : Fin s → Fin n, ((PP J X R0).card : ℝ) ≤ (n : ℝ) ^ s * ((s : ℝ) * D / n) := by
  have h1 : ∀ J : Fin s → Fin n, ((PP J X R0).card : ℝ) = ∑ k, (rowCh X R0 (J k) : ℝ) := by
    intro J
    rw [card_PP]
    exact Nat.cast_sum _ _
  have h2 : ∑ J : Fin s → Fin n, ((PP J X R0).card : ℝ)
      = ∑ k : Fin s, ∑ J : Fin s → Fin n, (rowCh X R0 (J k) : ℝ) := by
    rw [Finset.sum_congr rfl (fun J _ => h1 J)]
    exact Finset.sum_comm
  have h3 : ∀ k : Fin s, ∑ J : Fin s → Fin n, (rowCh X R0 (J k) : ℝ)
      = ((∑ i, rowCh X R0 i : ℕ) : ℝ) * (n : ℝ) ^ (s - 1) := by
    intro k
    rw [sum_seq_coord s (fun j => (rowCh X R0 j : ℝ)) k, Nat.cast_sum]
  have hpow : (n : ℝ) ^ s = (n : ℝ) ^ (s - 1) * n := by
    rw [← pow_succ]
    congr 1
    omega
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
  rw [h2, Finset.sum_congr rfl (fun k _ => h3 k)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hp : (0 : ℝ) ≤ (n : ℝ) ^ (s - 1) := by positivity
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have key : (s : ℝ) * (((∑ i, rowCh X R0 i : ℕ) : ℝ) * (n : ℝ) ^ (s - 1))
      ≤ s * (D * (n : ℝ) ^ (s - 1)) := by
    refine mul_le_mul_of_nonneg_left ?_ hs0
    exact mul_le_mul_of_nonneg_right hD hp
  calc (s : ℝ) * (((∑ i, rowCh X R0 i : ℕ) : ℝ) * (n : ℝ) ^ (s - 1))
      ≤ s * (D * (n : ℝ) ^ (s - 1)) := key
    _ = (n : ℝ) ^ s * ((s : ℝ) * D / n) := by
        rw [hpow]
        first | (field_simp; done) | (field_simp; ring)

/-- Expected number of errors of the sampled rule. -/
lemma sum_EE_le {n : ℕ} (hn : 0 < n) {X : SignMatrix n} (hX : Orth X) (R1 : SignMatrix n)
    (skip : Finset (Fin n)) (s : ℕ) (hs : 0 < s) (T : ℕ) (hT : 1 ≤ T)
    (hrow : ∀ i, i ∉ skip → rowCh X R1 i ≤ T) :
    ∑ J : Fin s → Fin n, ((EE J X R1 skip).card : ℝ)
      ≤ (n : ℝ) ^ 2 * (2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T))))) := by
  have h1 : ∀ J : Fin s → Fin n, ((EE J X R1 skip).card : ℝ)
      = ∑ p : Cell n, if (p.1 ∉ skip ∧
          guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0 := by
    intro J
    unfold EE
    rw [Finset.natCast_card_filter]
  have h2 : ∑ J : Fin s → Fin n, ((EE J X R1 skip).card : ℝ)
      = ∑ p : Cell n, ∑ J : Fin s → Fin n, if (p.1 ∉ skip ∧
          guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0 := by
    rw [Finset.sum_congr rfl (fun J _ => h1 J)]
    exact Finset.sum_comm
  have h3 : ∀ p : Cell n, (∑ J : Fin s → Fin n, if (p.1 ∉ skip ∧
          guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0)
      ≤ 2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T)))) := by
    intro p
    have hb : (0 : ℝ) ≤ 2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T)))) := by positivity
    by_cases hp : p.1 ∈ skip
    · have : ∀ J : Fin s → Fin n, (if (p.1 ∉ skip ∧
          guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0) = 0 := by
        intro J
        rw [if_neg]
        exact fun h => h.1 hp
      rw [Finset.sum_congr rfl (fun J _ => this J)]
      simp only [Finset.sum_const_zero]
      exact hb
    · have hdiff : (univ.filter fun c => X p.1 c ≠ R1 p.1 c).card ≤ T := hrow p.1 hp
      have hg := guess_err_count hn hX s hs p.1 (R1 p.1) T hT hdiff p.2
      calc (∑ J : Fin s → Fin n, if (p.1 ∉ skip ∧
              guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0)
          = ((univ.filter fun J : Fin s → Fin n =>
              guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2).card : ℝ) := by
            rw [Finset.natCast_card_filter]
            refine Finset.sum_congr rfl (fun J _ => ?_)
            by_cases hq : guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2
            · rw [if_pos ⟨hp, hq⟩, if_pos hq]
            · rw [if_neg (fun h => hq h.2), if_neg hq]
        _ ≤ _ := hg
  rw [h2]
  calc ∑ p : Cell n, ∑ J : Fin s → Fin n, (if (p.1 ∉ skip ∧
          guess J p.1 (fun k => X (J k)) (R1 p.1) p.2 ≠ X p.1 p.2) then (1 : ℝ) else 0)
      ≤ ∑ p : Cell n, 2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T)))) :=
        Finset.sum_le_sum (fun p _ => h3 p)
    _ = (n : ℝ) ^ 2 * (2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T))))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

end Sparse
end LocalCount
