import LocalCount.Level.Defs

/-!
# Pivots of a subspace (plan item E3b)

For a subspace `U ≤ ℚ^m` and a coordinate set `D`, a coordinate `j ∉ D` is a *pivot* of `U` if the
functional `v ↦ v j` on `U` is not a linear combination of the functionals `v ↦ v j'` with `j' < j`,
`j' ∉ D`.

* `card_pivots_le` : there are at most `dim U` pivots;
* `eval_zero_of_mem_pspan` : at a nonpivot `j`, a vector of `U` that vanishes at all earlier
  coordinates outside `D` vanishes at `j`;
* `decode_vec` : two integer vectors whose difference lies in `U`, with the same corrections
  `y j - guess j y` at the pivots (`guess j y` depending only on `y j'`, `j' < j`, `j' ∉ D`), agree
  at every coordinate outside `D`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Pivot

variable {m : ℕ}

/-- The coordinate functional `v ↦ v j` on `U`. -/
def phi (U : Sub m) (j : Fin m) : Module.Dual ℚ U :=
  (LinearMap.proj j : Vec m →ₗ[ℚ] ℚ) ∘ₗ U.subtype

lemma phi_apply (U : Sub m) (j : Fin m) (w : U) : phi U j w = w.1 j := rfl

/-- The span of the functionals of the earlier coordinates outside `D`. -/
def pspan (U : Sub m) (D : Finset (Fin m)) (j : Fin m) : Submodule ℚ (Module.Dual ℚ U) :=
  Submodule.span ℚ (phi U '' {j' | j' < j ∧ j' ∉ D})

/-- `j` is a pivot of `U` (relative to `D`). -/
def IsPivot (U : Sub m) (D : Finset (Fin m)) (j : Fin m) : Prop :=
  j ∉ D ∧ phi U j ∉ pspan U D j

/-- The set of pivots. -/
def pivots (U : Sub m) (D : Finset (Fin m)) : Finset (Fin m) :=
  Finset.univ.filter fun j => IsPivot U D j

theorem linIndep_pivots (U : Sub m) (D : Finset (Fin m)) :
    LinearIndependent ℚ (fun j : ↥(pivots U D) => phi U j.1) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  have hne' : (s.filter fun x => g x ≠ 0).Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (s.filter fun x => g x ≠ 0)
    (fun x : ↥(pivots U D) => x.1) hne'
  rw [Finset.mem_filter] at hj
  obtain ⟨hjs, hgj⟩ := hj
  have hpj : IsPivot U D j.1 := (Finset.mem_filter.mp j.2).2
  have hsum : ∑ x ∈ s, g x • phi U x.1 = 0 := hg
  have h1 : g j • phi U j.1 = -∑ x ∈ s.erase j, g x • phi U x.1 := by
    have h0 := Finset.add_sum_erase s (fun x => g x • phi U x.1) hjs
    exact eq_neg_of_add_eq_zero_left (h0.trans hsum)
  have h2 : g j • phi U j.1 ∈ pspan U D j.1 := by
    rw [h1]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun x hx => ?_)
    rcases eq_or_ne (g x) 0 with h0 | h0
    · rw [h0, zero_smul]
      exact Submodule.zero_mem _
    · have hxs : x ∈ s := (Finset.mem_erase.mp hx).2
      have hle : x.1 ≤ j.1 := hmax x (Finset.mem_filter.mpr ⟨hxs, h0⟩)
      have hlt : x.1 < j.1 := by
        refine lt_of_le_of_ne hle ?_
        intro heq
        exact (Finset.mem_erase.mp hx).1 (Subtype.ext heq)
      have hxD : x.1 ∉ D := (Finset.mem_filter.mp x.2).2.1
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_image_of_mem (phi U) (show x.1 ∈ {j' | j' < j.1 ∧ j' ∉ D} from ⟨hlt, hxD⟩)))
  have h3 : phi U j.1 ∈ pspan U D j.1 := by
    have h4 := Submodule.smul_mem (pspan U D j.1) (g j)⁻¹ h2
    rwa [smul_smul, inv_mul_cancel₀ hgj, one_smul] at h4
  exact hpj.2 h3

/-- **Pivot count.** `U` has at most `dim U` pivots. -/
theorem card_pivots_le (U : Sub m) (D : Finset (Fin m)) : (pivots U D).card ≤ dim U := by
  have h := (linIndep_pivots U D).fintype_card_le_finrank
  rw [Fintype.card_coe, Subspace.dual_finrank_eq] at h
  exact h

/-- At a nonpivot, a vector of `U` vanishing at the earlier coordinates outside `D` vanishes. -/
lemma eval_zero_of_mem_pspan {U : Sub m} {D : Finset (Fin m)} {j : Fin m} {w : U}
    (hz : ∀ j', j' < j → j' ∉ D → w.1 j' = 0) (h : phi U j ∈ pspan U D j) : w.1 j = 0 := by
  have hle : pspan U D j ≤ LinearMap.ker (Module.Dual.eval ℚ U w) := by
    unfold pspan
    rw [Submodule.span_le]
    rintro f ⟨j', ⟨hlt, hnD⟩, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.Dual.eval_apply, phi_apply]
    exact hz j' hlt hnD
  have h' := hle h
  simp only [LinearMap.mem_ker, Module.Dual.eval_apply, phi_apply] at h'
  exact h'

/-- **Prefix decoding.** If `Y - Y' ∈ U` and the corrections `y j - guess j y` agree at every pivot
(with `guess j y` depending only on the earlier coordinates outside `D`), then `Y` and `Y'` agree
outside `D`. -/
theorem decode_vec (U : Sub m) (D : Finset (Fin m)) (guess : Fin m → IVec m → ℤ)
    (hguess : ∀ (j : Fin m) (y y' : IVec m), (∀ j', j' < j → j' ∉ D → y j' = y' j') →
      guess j y = guess j y')
    (Y Y' : IVec m) (hU : toVec Y - toVec Y' ∈ U)
    (hpiv : ∀ j, IsPivot U D j → Y j - guess j Y = Y' j - guess j Y') :
    ∀ j, j ∉ D → Y j = Y' j := by
  have key : ∀ n : ℕ, ∀ j : Fin m, j.val = n → j ∉ D → Y j = Y' j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j hjn hjD
      have hprev : ∀ j', j' < j → j' ∉ D → Y j' = Y' j' := by
        intro j' hlt hD'
        have hlt' : j'.val < j.val := hlt
        exact ih j'.val (by omega) j' rfl hD'
      by_cases hp : IsPivot U D j
      · have h1 := hpiv j hp
        have h2 := hguess j Y Y' hprev
        omega
      · have hmem : phi U j ∈ pspan U D j := by
          by_contra hn
          exact hp ⟨hjD, hn⟩
        have hz : ∀ j', j' < j → j' ∉ D →
            (⟨toVec Y - toVec Y', hU⟩ : ↥U).1 j' = 0 := by
          intro j' hlt hD'
          show (toVec Y - toVec Y') j' = 0
          have e := hprev j' hlt hD'
          simp only [Pi.sub_apply, toVec, e, sub_self]
        have h0 := eval_zero_of_mem_pspan (w := ⟨toVec Y - toVec Y', hU⟩) hz hmem
        have h4 : (toVec Y - toVec Y') j = 0 := h0
        simp only [Pi.sub_apply, toVec, sub_eq_zero] at h4
        exact_mod_cast h4
  intro j hj
  exact key j.val j rfl hj

end Pivot
end LocalCount.Level
