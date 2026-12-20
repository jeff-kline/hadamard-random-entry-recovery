import LocalCount.Level.Defs

/-!
# Lemma 2.5 (fibres): proof

Choose a coordinate set `I` of minimal size such that a vector of `X` vanishing on `I` is zero.
Minimality gives `|I|` linearly independent vectors of `X`, so `|I| ≤ dim X`; and the projection to
the coordinates `I` is injective on `F`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Proofs

lemma exists_pivot_set {m : ℕ} (X : Sub m) :
    ∃ I : Finset (Fin m), I.card ≤ dim X ∧ ∀ x ∈ X, (∀ i ∈ I, x i = 0) → x = 0 := by
  obtain ⟨I, hI, hmin⟩ := Finset.exists_min_image
    (univ.filter fun I : Finset (Fin m) => ∀ x ∈ X, (∀ i ∈ I, x i = 0) → x = 0) Finset.card
    ⟨univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x _ h => by
      funext i; exact h i (Finset.mem_univ _)⟩⟩
  have hIP : ∀ x ∈ X, (∀ i ∈ I, x i = 0) → x = 0 := (Finset.mem_filter.mp hI).2
  refine ⟨I, ?_, hIP⟩
  -- for each i ∈ I, a witness vector
  have hw : ∀ i : I, ∃ v ∈ X, (∀ j ∈ I.erase i, v j = 0) ∧ v i ≠ 0 := by
    intro i
    by_contra hcon
    push_neg at hcon
    have hP : I.erase i ∈ univ.filter fun I : Finset (Fin m) =>
        ∀ x ∈ X, (∀ i ∈ I, x i = 0) → x = 0 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro x hx hxz
      apply hIP x hx
      intro j hj
      by_cases hji : j = (i : Fin m)
      · rw [hji]; exact hcon x hx hxz
      · exact hxz j (Finset.mem_erase.mpr ⟨hji, hj⟩)
    have := hmin _ hP
    have h2 : (I.erase i).card < I.card := Finset.card_erase_lt_of_mem i.2
    omega
  choose v hvX hv0 hvi using hw
  have hli : LinearIndependent ℚ (fun i : I => (⟨v i, hvX i⟩ : X)) := by
    apply LinearIndependent.of_comp X.subtype
    rw [linearIndependent_iff']
    intro s c hs j hj
    have h := congrFun hs j
    simp only [Function.comp, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at h
    rw [Finset.sum_eq_single j] at h
    · exact (mul_eq_zero.mp h).resolve_right (hvi j)
    · intro k _ hkj
      have : v k j = 0 := hv0 k j (Finset.mem_erase.mpr ⟨fun e => hkj (Subtype.ext e.symm), j.2⟩)
      rw [this, mul_zero]
    · intro hj'; exact absurd hj hj'
  have := hli.fintype_card_le_finrank
  simpa [dim] using this

theorem fibres_aux {m : ℕ} (F : Finset (IVec m)) (X : Sub m) (b : ℕ)
    (hdiff : ∀ y ∈ F, ∀ y' ∈ F, (fun i => ((y i : ℤ) : ℚ)) - (fun i => ((y' i : ℤ) : ℚ)) ∈ X)
    (hbox : F ⊆ Fintype.piFinset fun _ : Fin m => Finset.Icc (-(b : ℤ)) b) :
    F.card ≤ (2 * b + 1) ^ dim X := by
  obtain ⟨I, hIc, hIP⟩ := exists_pivot_set X
  have hmaps : ∀ y ∈ F, (fun i : I => y i) ∈
      Fintype.piFinset (fun _ : I => Finset.Icc (-(b : ℤ)) b) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    exact (Fintype.mem_piFinset.mp (hbox hy)) i
  have hinj : Set.InjOn (fun y : IVec m => (fun i : I => y i)) (F : Set (IVec m)) := by
    intro y hy y' hy' h
    have hd := hdiff y hy y' hy'
    have h0 := hIP _ hd (fun i hi => by
      have := congrFun h ⟨i, hi⟩
      simp only at this
      simp [this])
    funext i
    have := congrFun h0 i
    simp only [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  have hcard : (Fintype.piFinset (fun _ : I => Finset.Icc (-(b : ℤ)) b)).card = (2 * b + 1) ^ I.card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
    congr 1
    omega
  calc F.card ≤ _ := hc
    _ = (2 * b + 1) ^ I.card := hcard
    _ ≤ (2 * b + 1) ^ dim X := pow_le_pow_right₀ (by omega) hIc

end Proofs
end LocalCount.Level
