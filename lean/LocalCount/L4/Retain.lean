import LocalCount.L4.Fibre
import LocalCount.Level.Defs

/-!
# One round of restrictions (plan §2, `retain_fibre`)

For a nonempty family `F` of `t × m` integer arrays, a map `φ` to subsets of rows (the final anchor
set) and frozen lists `Cf` of log size at most `B`, a nonempty subfamily `F'` has a common `φ`-value
`S'` and common values on `S' \ S`, and
`ℒ(F) ≤ ℒ(F') + t log 2 + |S' \ S| B`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

lemma logc_two_pow (t : ℕ) : (1 : ℝ) ≤ 2 ^ t := by
  exact_mod_cast Nat.one_le_two_pow

lemma logc_image_subsets {α : Type*} {t : ℕ} (F : Finset α) (φ : α → Finset (Fin t)) :
    logc (F.image φ) ≤ t * Real.log 2 := by
  have hc : ((F.image φ).card : ℝ) ≤ (2 : ℝ) ^ t := by
    have h1 : (F.image φ).card ≤ 2 ^ t := by
      calc (F.image φ).card ≤ Fintype.card (Finset (Fin t)) := Finset.card_le_univ _
        _ = 2 ^ t := by rw [Fintype.card_finset, Fintype.card_fin]
    exact_mod_cast h1
  have := logc_le_of_card_le hc (logc_two_pow t)
  rw [Real.log_pow] at this
  exact this

/-- Restriction to a common anchor set and common new anchor values. -/
lemma retain_step {m t : ℕ} (F : Finset (Fin t → IVec m)) (hF : F.Nonempty)
    (S : Finset (Fin t)) (φ : (Fin t → IVec m) → Finset (Fin t))
    (Cf : Fin t → Finset (IVec m)) (B : ℝ) (hB0 : 0 ≤ B)
    (hCf : ∀ A ∈ F, ∀ j ∈ φ A \ S, A j ∈ Cf j ∧ logc (Cf j) ≤ B) :
    ∃ (F' : Finset (Fin t → IVec m)) (S' : Finset (Fin t)), F' ⊆ F ∧ F'.Nonempty ∧
      (∀ A ∈ F', φ A = S') ∧ (∀ A ∈ F', ∀ A' ∈ F', ∀ j ∈ S' \ S, A j = A' j) ∧
      logc F ≤ logc F' + t * Real.log 2 + ((S' \ S).card : ℝ) * B := by
  obtain ⟨G1, hG1F, hG1ne, hG1c, h1⟩ := fibre_log F hF φ
  obtain ⟨A0, hA0⟩ := hG1ne
  set S' : Finset (Fin t) := φ A0 with hS'
  have hφG1 : ∀ A ∈ G1, φ A = S' := fun A hA => hG1c A hA A0 hA0
  set D : Finset (Fin t) := S' \ S with hD
  let g : (Fin t → IVec m) → (Fin t → IVec m) := fun A j => if j ∈ D then A j else 0
  obtain ⟨G2, hG2G1, hG2ne, hG2c, h2⟩ := fibre_log G1 ⟨A0, hA0⟩ g
  have hmemD : ∀ j ∈ D, ∀ A ∈ G1, A j ∈ Cf j ∧ logc (Cf j) ≤ B := by
    intro j hj A hA
    apply hCf A (hG1F hA) j
    rw [hφG1 A hA]
    exact hj
  -- the image of `g`
  have hsub : G1.image g ⊆ Fintype.piFinset (fun j => if j ∈ D then Cf j else {0}) := by
    intro Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ D
    · show (if j ∈ D then A j else (0 : IVec m)) ∈ (if j ∈ D then Cf j else ({0} : Finset (IVec m)))
      rw [if_pos hj, if_pos hj]
      exact (hmemD j hj A hA).1
    · show (if j ∈ D then A j else (0 : IVec m)) ∈ (if j ∈ D then Cf j else ({0} : Finset (IVec m)))
      rw [if_neg hj, if_neg hj]
      exact Finset.mem_singleton_self _
  set Pr : ℝ := ∏ j, (if j ∈ D then ((Cf j).card : ℝ) else 1) with hPr
  have hpos : 0 < Pr := by
    apply Finset.prod_pos
    intro j _
    by_cases hj : j ∈ D
    · rw [if_pos hj]
      have : (Cf j).Nonempty := ⟨A0 j, (hmemD j hj A0 hA0).1⟩
      exact_mod_cast Finset.card_pos.mpr this
    · rw [if_neg hj]
      exact one_pos
  have hcardle : ((G1.image g).card : ℝ) ≤ Pr := by
    have h3 : (G1.image g).card ≤
        (Fintype.piFinset (fun j => if j ∈ D then Cf j else {0})).card :=
      Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h3
    have h4 : (((G1.image g).card : ℕ) : ℝ) ≤
        ((∏ j, (if j ∈ D then Cf j else {0} : Finset (IVec m)).card : ℕ) : ℝ) := by
      exact_mod_cast h3
    rw [Nat.cast_prod] at h4
    refine le_trans h4 (le_of_eq ?_)
    rw [hPr]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ D
    · simp [hj]
    · simp [hj]
  have hlogP : Real.log Pr ≤ (D.card : ℝ) * B := by
    rw [hPr, Real.log_prod]
    · have : ∀ j ∈ (Finset.univ : Finset (Fin t)),
          Real.log (if j ∈ D then ((Cf j).card : ℝ) else 1) ≤ if j ∈ D then B else 0 := by
        intro j _
        by_cases hj : j ∈ D
        · rw [if_pos hj, if_pos hj]
          have hne : (Cf j).Nonempty := ⟨A0 j, (hmemD j hj A0 hA0).1⟩
          have := (hmemD j hj A0 hA0).2
          rwa [logc_of_nonempty hne] at this
        · rw [if_neg hj, if_neg hj]
          simp
      refine le_trans (Finset.sum_le_sum this) (le_of_eq ?_)
      first
        | (rw [Finset.sum_ite_mem]; simp)
        | simp
        | (rw [← Finset.sum_filter]; simp [Finset.filter_mem_eq_inter])
    · intro j _
      by_cases hj : j ∈ D
      · rw [if_pos hj]
        have : (Cf j).Nonempty := ⟨A0 j, (hmemD j hj A0 hA0).1⟩
        exact_mod_cast (Finset.card_pos.mpr this).ne'
      · rw [if_neg hj]; exact one_ne_zero
  have himg : logc (G1.image g) ≤ (D.card : ℝ) * B := by
    have hle : ((G1.image g).card : ℝ) ≤ Real.exp ((D.card : ℝ) * B) := by
      calc ((G1.image g).card : ℝ) ≤ Pr := hcardle
        _ = Real.exp (Real.log Pr) := (Real.exp_log hpos).symm
        _ ≤ Real.exp ((D.card : ℝ) * B) := Real.exp_le_exp.mpr hlogP
    have h1' : (1 : ℝ) ≤ Real.exp ((D.card : ℝ) * B) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hB0)
    have := logc_le_of_card_le hle h1'
    rwa [Real.log_exp] at this
  refine ⟨G2, S', fun A hA => hG1F (hG2G1 hA), hG2ne, fun A hA => hφG1 A (hG2G1 hA), ?_, ?_⟩
  · intro A hA A' hA' j hj
    have h : (if j ∈ D then A j else 0) = (if j ∈ D then A' j else 0) :=
      congrFun (hG2c A hA A' hA') j
    rwa [if_pos hj, if_pos hj] at h
  · have h3 := logc_image_subsets F φ
    have himg' : logc (G1.image g) ≤ ((S' \ S).card : ℝ) * B := himg
    linarith [h1, h2, himg', h3]

end LocalCount.L4
