import LocalCount.Defs

/-!
# All targets at once (Proposition 1.3) -- helper lemmas
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma mem_hadamards {n : ℕ} {H : SignMatrix n} : H ∈ hadamards n ↔ IsHadamard H := by
  simp [hadamards]

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

lemma sgn_mul_eq (a b : Bool) : sgn a * sgn b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> simp [sgn]

/-- Two distinct rows of a Hadamard matrix agree in exactly `n/2` columns. -/
lemma agree_card {n : ℕ} {Y0 : SignMatrix n} (hY : IsHadamard Y0) {i j : Fin n} (hij : i ≠ j) :
    2 * (univ.filter fun k => Y0 i k = Y0 j k).card = n := by
  have h0 := hY i j
  rw [if_neg hij] at h0
  have h3 : ∑ k, (1 + sgn (Y0 i k) * sgn (Y0 j k)) = (n : ℤ) := by
    rw [Finset.sum_add_distrib, h0]
    simp
  have h4 : ∀ k, (1 + sgn (Y0 i k) * sgn (Y0 j k)) = 2 * (if Y0 i k = Y0 j k then (1 : ℤ) else 0) := by
    intro k
    rw [sgn_mul_eq]
    split_ifs <;> norm_num
  have h5 : ∑ k, (2 * (if Y0 i k = Y0 j k then (1 : ℤ) else 0)) = (n : ℤ) := by
    rw [← h3]
    exact Finset.sum_congr rfl (fun k _ => (h4 k).symm)
  rw [← Finset.mul_sum, Finset.sum_boole] at h5
  exact_mod_cast h5

/-- Number of cells of `M` in row `i`. -/
def rowCount {n : ℕ} (M : Finset (Cell n)) (i : Fin n) : ℕ := (M.filter fun p => p.1 = i).card

lemma exists_pair {n : ℕ} (hn : 2 ≤ n) (M : Finset (Cell n)) (hM : 4 * M.card ≤ n ^ 2) :
    ∃ i j : Fin n, i ≠ j ∧ 2 * (rowCount M i + rowCount M j) ≤ n := by
  have htot : ∑ i, rowCount M i = M.card := by
    have := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := M)
      (t := (univ : Finset (Fin n))) (by intro p _; simp)
    exact this.symm
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ (rowCount M) hne
  have hci : (univ.erase i).card + 1 = n := by
    rw [Finset.card_erase_of_mem (mem_univ i)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hne2 : (univ.erase i).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j, hjm, hj⟩ := Finset.exists_min_image (univ.erase i) (rowCount M) hne2
  have hji : j ≠ i := (Finset.mem_erase.mp hjm).1
  have hcj : (univ.erase j).card + 1 = n := by
    rw [Finset.card_erase_of_mem (mem_univ j)]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  have hA : rowCount M i + (univ.erase i).card * rowCount M j ≤ M.card := by
    rw [← htot, ← Finset.add_sum_erase univ (rowCount M) (mem_univ i)]
    have := Finset.card_nsmul_le_sum (univ.erase i) (rowCount M) (rowCount M j) hj
    rw [smul_eq_mul] at this
    exact Nat.add_le_add_left this _
  have hB : rowCount M j + (univ.erase j).card * rowCount M i ≤ M.card := by
    rw [← htot, ← Finset.add_sum_erase univ (rowCount M) (mem_univ j)]
    have := Finset.card_nsmul_le_sum (univ.erase j) (rowCount M) (rowCount M i)
      (fun k _ => hi k (mem_univ k))
    rw [smul_eq_mul] at this
    exact Nat.add_le_add_left this _
  have hcc : (univ.erase j).card = (univ.erase i).card := by omega
  rw [hcc] at hB
  have e := congrArg (fun t => t * (rowCount M i + rowCount M j)) hci
  simp only at e
  have h5 : n * (2 * (rowCount M i + rowCount M j)) ≤ n * n := by
    nlinarith [e, hA, hB, hM]
  exact ⟨i, j, hji.symm, Nat.le_of_mul_le_mul_left h5 (by omega)⟩

lemma exists_perm {n : ℕ} (S Ag : Finset (Fin n)) (h : S.card ≤ Ag.card) :
    ∃ σ : Fin n ≃ Fin n, ∀ c ∈ S, σ c ∈ Ag := by
  obtain ⟨e⟩ : Nonempty (S ↪ Ag) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f : Fin n → Fin n := fun c => if hc : c ∈ S then (e ⟨c, hc⟩ : Fin n) else c
  have hfS : ∀ c (hc : c ∈ S), f c = (e ⟨c, hc⟩ : Fin n) := fun c hc => by
    simp only [f, dif_pos hc]
  have hinj : Set.InjOn f ↑S := by
    intro a ha b hb hab
    rw [hfS a (Finset.mem_coe.mp ha), hfS b (Finset.mem_coe.mp hb)] at hab
    have := e.injective (Subtype.ext hab)
    exact congrArg Subtype.val this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin n)
    (t := (univ : Finset (Fin n))) (f := f) (s := S) (by simp) (Finset.subset_univ _) hinj
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun c hc => ?_⟩
  show ((g c : Fin n)) ∈ Ag
  rw [hg c hc, hfS c hc]
  exact (e ⟨c, hc⟩).2

/-- Permute the columns. -/
def permCols {n : ℕ} (Y0 : SignMatrix n) (σ : Fin n ≃ Fin n) : SignMatrix n :=
  fun a c => Y0 a (σ c)

/-- Interchange rows `i` and `j`. -/
def swapRows {n : ℕ} (Y : SignMatrix n) (i j : Fin n) : SignMatrix n :=
  fun a c => Y (Equiv.swap i j a) c

lemma permCols_apply {n : ℕ} (Y0 : SignMatrix n) (σ : Fin n ≃ Fin n) (a c : Fin n) :
    permCols Y0 σ a c = Y0 a (σ c) := rfl

lemma swapRows_apply {n : ℕ} (Y : SignMatrix n) (i j a c : Fin n) :
    swapRows Y i j a c = Y (Equiv.swap i j a) c := rfl

lemma isHadamard_permCols {n : ℕ} {Y0 : SignMatrix n} (h : IsHadamard Y0) (σ : Fin n ≃ Fin n) :
    IsHadamard (permCols Y0 σ) := by
  intro a b
  calc ∑ k, sgn (permCols Y0 σ a k) * sgn (permCols Y0 σ b k)
      = ∑ k, sgn (Y0 a k) * sgn (Y0 b k) :=
        Equiv.sum_comp σ (fun k => sgn (Y0 a k) * sgn (Y0 b k))
    _ = _ := h a b

lemma isHadamard_swapRows {n : ℕ} {Y : SignMatrix n} (h : IsHadamard Y) (i j : Fin n) :
    IsHadamard (swapRows Y i j) := by
  intro a b
  have := h (Equiv.swap i j a) (Equiv.swap i j b)
  calc ∑ k, sgn (swapRows Y i j a k) * sgn (swapRows Y i j b k)
      = ∑ k, sgn (Y (Equiv.swap i j a) k) * sgn (Y (Equiv.swap i j b) k) := rfl
    _ = if Equiv.swap i j a = Equiv.swap i j b then (n : ℤ) else 0 := this
    _ = if a = b then (n : ℤ) else 0 := by
        by_cases hab : a = b <;> simp [hab]

theorem all_targets_aux {n : ℕ} (hn : 2 ≤ n) (hex : (hadamards n).Nonempty)
    (M : Finset (Cell n)) (hM : 4 * M.card ≤ n ^ 2) :
    ∃ Y ∈ hadamards n, ∃ Y' ∈ hadamards n, Y ≠ Y' ∧ AgreeOn M Y Y' := by
  obtain ⟨i, j, hij, hsum⟩ := exists_pair hn M hM
  obtain ⟨Y0, hY0⟩ := hex
  rw [mem_hadamards] at hY0
  have hAg : 2 * (univ.filter fun k => Y0 i k = Y0 j k).card = n := agree_card hY0 hij
  have hS : ((M.filter fun p => p.1 = i ∨ p.1 = j).image Prod.snd).card
      ≤ (univ.filter fun k => Y0 i k = Y0 j k).card := by
    have h1 : ((M.filter fun p => p.1 = i ∨ p.1 = j).image Prod.snd).card
        ≤ (M.filter fun p => p.1 = i ∨ p.1 = j).card := Finset.card_image_le
    have h2 : (M.filter fun p => p.1 = i ∨ p.1 = j).card ≤ rowCount M i + rowCount M j := by
      rw [Finset.filter_or]
      exact Finset.card_union_le _ _
    omega
  obtain ⟨σ, hσ⟩ := exists_perm _ _ hS
  have hYH : IsHadamard (permCols Y0 σ) := isHadamard_permCols hY0 σ
  refine ⟨permCols Y0 σ, mem_hadamards.mpr hYH, swapRows (permCols Y0 σ) i j,
    mem_hadamards.mpr (isHadamard_swapRows hYH i j), ?_, ?_⟩
  · intro h
    have hrow : permCols Y0 σ i = permCols Y0 σ j := by
      funext c
      have := congrFun (congrFun h i) c
      rw [swapRows_apply, Equiv.swap_apply_left] at this
      exact this
    have h0 := hYH i j
    rw [if_neg hij, hrow] at h0
    simp only [sgn_mul_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h0
    omega
  · unfold AgreeOn
    intro p hp
    have hmem : (p.1 = i ∨ p.1 = j) →
        σ p.2 ∈ (univ.filter fun k => Y0 i k = Y0 j k) := by
      intro hp1
      exact hσ _ (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hp1⟩, rfl⟩)
    rw [swapRows_apply]
    by_cases h1 : p.1 = i
    · have h := (Finset.mem_filter.mp (hmem (Or.inl h1))).2
      rw [h1, Equiv.swap_apply_left]
      exact h
    · by_cases h2 : p.1 = j
      · have h := (Finset.mem_filter.mp (hmem (Or.inr h2))).2
        rw [h2, Equiv.swap_apply_right]
        exact h.symm
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

end L1
end LocalCount
