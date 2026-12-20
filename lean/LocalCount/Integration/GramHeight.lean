import LocalCount.Integration.IntegralBasis
import LocalCount.L4Plus.Height

/-!
# Track A, part 3: the height data `gramHeight`

`H V` is the Gram determinant of a `ℤ`-basis of `V ∩ ℤ^m`. We prove `1 ≤ H V`, `H (E J) = 1` and
Stuhler's inequality `H (V ⊓ W) * H (V ⊔ W) ≤ H V * H W`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-! ### Coordinate subspaces -/

theorem mem_E {J : Finset (Fin m)} {x : Vec m} : x ∈ E J ↔ ∀ i, i ∉ J → x i = 0 := by
  simp [E, Submodule.mem_iInf, LinearMap.mem_ker]

theorem dot_single (a b : Fin m) :
    dot (toVec (Pi.single a (1 : ℤ) : IVec m)) (toVec (Pi.single b (1 : ℤ) : IVec m)) =
      if a = b then 1 else 0 := by
  unfold dot
  rw [Finset.sum_eq_single a]
  · simp [toVec, Pi.single_apply]
  · intro k _ hk
    simp [toVec, Pi.single_apply, hk]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem isLatBasis_E (J : Finset (Fin m)) :
    IsLatBasis (E J) (fun i : J => toVec (Pi.single (i : Fin m) (1 : ℤ) : IVec m)) := by
  refine ⟨?_, ?_⟩
  · have h1 : LinearIndependent ℤ
        (fun i : Fin m => toVecLin m (Pi.single i (1 : ℤ) : IVec m)) := by
      have := (Pi.basisFun ℤ (Fin m)).linearIndependent.map' (toVecLin m)
        (LinearMap.ker_eq_bot.2 toVecLin_injective)
      have h2 : (fun i : Fin m => toVecLin m (Pi.single i (1 : ℤ) : IVec m)) =
          ⇑(toVecLin m) ∘ ⇑(Pi.basisFun ℤ (Fin m)) := by
        funext i
        simp [Pi.basisFun_apply]
      rw [h2]
      exact this
    exact h1.comp (fun i : J => (i : Fin m)) Subtype.val_injective
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      refine mem_LamZ.2 ⟨?_, _, rfl⟩
      rw [mem_E]
      intro k hk
      have hne : k ≠ (i : Fin m) := fun h => hk (by rw [h]; exact i.2)
      simp [toVec, Pi.single_apply, hne]
    · intro v hv
      obtain ⟨hvE, z, rfl⟩ := mem_LamZ.1 hv
      rw [mem_E] at hvE
      have hz : ∀ k, k ∉ J → z k = 0 := fun k hk => by
        have := hvE k hk
        simpa [toVec] using this
      have hrep : toVec z =
          ∑ i : J, z (i : Fin m) • toVec (Pi.single (i : Fin m) (1 : ℤ) : IVec m) := by
        funext k
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply]
        rw [Finset.sum_coe_sort J (fun i => z i • toVec (Pi.single i (1 : ℤ) : IVec m) k)]
        by_cases hk : k ∈ J
        · rw [Finset.sum_eq_single k]
          · simp [toVec, Pi.single_apply]
          · intro i _ hik
            simp [toVec, Pi.single_apply, Ne.symm hik]
          · intro h
            exact absurd hk h
        · have hk0 : toVec z k = 0 := by simp [toVec, hz k hk]
          rw [hk0]
          refine (Finset.sum_eq_zero fun i hi => ?_).symm
          have hne : k ≠ i := fun h => hk (by rw [h]; exact hi)
          simp [toVec, Pi.single_apply, hne]
      rw [hrep]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem Hq_E (J : Finset (Fin m)) : Hq (E J) = 1 := by
  have h := (isLatBasis_E J).gd_eq_Hq
  rw [← h]
  unfold gd
  have : Gm (fun i : J => toVec (Pi.single (i : Fin m) (1 : ℤ) : IVec m)) = 1 := by
    ext i j
    simp only [Gm, Matrix.of_apply, Matrix.one_apply, dot_single]
    simp
  rw [this, Matrix.det_one]

/-! ### Stuhler's inequality -/

theorem span_sum_elim {ι κ : Type*} (a : ι → Vec m) (b : κ → Vec m) :
    Submodule.span ℚ (Set.range (Sum.elim a b)) =
      Submodule.span ℚ (Set.range a) ⊔ Submodule.span ℚ (Set.range b) := by
  rw [Set.Sum.elim_range, Submodule.span_union]

/-- An independent family of integer points, as many as the dimension, has Gram determinant at
least `Hq V`. -/
theorem Hq_le_gd_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι] (V : Sub m) (c : ι → Vec m)
    (hli : LinearIndependent ℚ c) (hmem : ∀ i, c i ∈ LamZ V) (hcard : Fintype.card ι = dim V) :
    Hq V ≤ gd c := by
  obtain ⟨g, hg⟩ := exists_isLatBasis V
  let eq : ι ≃ Fin (dim V) := Fintype.equivOfCardEq (by rw [hcard, Fintype.card_fin])
  have hcoef : ∀ i : Fin (dim V), ∃ P : Fin (dim V) → ℤ,
      c (eq.symm i) = ∑ j, (P j : ℚ) • g j := by
    intro i
    have hi : c (eq.symm i) ∈ Submodule.span ℤ (Set.range g) := by
      rw [hg.2]
      exact hmem _
    obtain ⟨P, hP⟩ := mem_span_range_fun hi
    refine ⟨P, ?_⟩
    rw [← hP]
    exact Finset.sum_congr rfl fun j _ => zsmul_vec _ _
  choose P hP using hcoef
  have hw : ∀ i, (fun i => c (eq.symm i)) i = ∑ j,
      (Matrix.of fun i j => ((((Matrix.of P : Matrix (Fin (dim V)) (Fin (dim V)) ℤ) i j : ℤ)) : ℚ)) i j •
        g j := by
    intro i
    simp only [Matrix.of_apply]
    exact hP i
  have h1 := gd_transform g (fun i => c (eq.symm i)) _ hw
  have h2 : gd (fun i => c (eq.symm i)) = gd c := gd_equiv eq.symm c
  have hpos : 0 < gd c := gd_pos hli
  rw [h2, det_intCast (Matrix.of P), ← Int.cast_pow, hg.gd_eq_Hq] at h1
  have hd0 : (Matrix.of P : Matrix (Fin (dim V)) (Fin (dim V)) ℤ).det ≠ 0 := by
    intro h0
    rw [h0] at h1
    simp at h1
    linarith
  have hd1 : (1 : ℚ) ≤ (((Matrix.of P : Matrix (Fin (dim V)) (Fin (dim V)) ℤ).det ^ 2 : ℤ) : ℚ) := by
    have h3 : (1 : ℤ) ≤ (Matrix.of P : Matrix (Fin (dim V)) (Fin (dim V)) ℤ).det ^ 2 := by
      have : 0 < (Matrix.of P : Matrix (Fin (dim V)) (Fin (dim V)) ℤ).det ^ 2 := by positivity
      linarith
    exact_mod_cast h3
  rw [h1]
  calc Hq V = 1 * Hq V := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hd1 (Hq_pos V).le

/-- Stuhler's inequality. -/
theorem Hq_submod (V W : Sub m) : Hq (V ⊓ W) * Hq (V ⊔ W) ≤ Hq V * Hq W := by
  obtain ⟨t, ht⟩ : ∃ t : Fin (dim (V ⊓ W)) → Vec m, IsLatBasis (V ⊓ W) t :=
    exists_isLatBasis _
  obtain ⟨s, e, hVe, -, -⟩ := exists_extend (inf_le_left : V ⊓ W ≤ V) ht
  obtain ⟨u, f, hWf, -, -⟩ := exists_extend (inf_le_right : V ⊓ W ≤ W) ht
  have hspanV : Submodule.span ℚ (Set.range t) ⊔ Submodule.span ℚ (Set.range e) = V := by
    rw [← span_sum_elim]
    exact hVe.span_rat
  have hspanW : Submodule.span ℚ (Set.range t) ⊔ Submodule.span ℚ (Set.range f) = W := by
    rw [← span_sum_elim]
    exact hWf.span_rat
  have hspan : Submodule.span ℚ (Set.range (Sum.elim t (Sum.elim e f))) = V ⊔ W := by
    have h1 : Submodule.span ℚ (Set.range (Sum.elim t (Sum.elim e f))) =
        (Submodule.span ℚ (Set.range t) ⊔ Submodule.span ℚ (Set.range e)) ⊔
          (Submodule.span ℚ (Set.range t) ⊔ Submodule.span ℚ (Set.range f)) := by
      rw [sup_sup_sup_comm, sup_idem, span_sum_elim, span_sum_elim]
    rw [h1, hspanV, hspanW]
  have hcV : dim (V ⊓ W) + s = dim V := by
    have := hVe.card_eq
    simpa [Fintype.card_sum] using this
  have hcW : dim (V ⊓ W) + u = dim W := by
    have := hWf.card_eq
    simpa [Fintype.card_sum] using this
  have hdimsup : dim (V ⊔ W) + dim (V ⊓ W) = dim V + dim W := by
    unfold dim
    exact Submodule.finrank_sup_add_finrank_inf_eq V W
  have hcard : Fintype.card (Fin (dim (V ⊓ W)) ⊕ (Fin s ⊕ Fin u)) = dim (V ⊔ W) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hli : LinearIndependent ℚ (Sum.elim t (Sum.elim e f)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hspan]
    exact hcard
  have hmemc : ∀ x, Sum.elim t (Sum.elim e f) x ∈ LamZ (V ⊔ W) := by
    intro x
    rcases x with i | x
    · exact LamZ_mono le_sup_left (hVe.mem (Sum.inl i))
    · rcases x with j | l
      · exact LamZ_mono le_sup_left (hVe.mem (Sum.inr j))
      · exact LamZ_mono le_sup_right (hWf.mem (Sum.inr l))
  have hbig : Hq (V ⊔ W) ≤ gd (Sum.elim t (Sum.elim e f)) :=
    Hq_le_gd_of_mem _ _ hli hmemc hcard
  have hA : gd t = Hq (V ⊓ W) := ht.gd_eq_Hq
  have hApos : 0 < Hq (V ⊓ W) := Hq_pos _
  have hspant : Submodule.span ℚ (Set.range t) = V ⊓ W := ht.span_rat
  have hV1 : Hq V = Hq (V ⊓ W) * gd (fun j => coprojU (V ⊓ W) (e j)) := by
    rw [← hVe.gd_eq_Hq, gd_sum_elim, hspant, hA]
  have hW1 : Hq W = Hq (V ⊓ W) * gd (fun l => coprojU (V ⊓ W) (f l)) := by
    rw [← hWf.gd_eq_Hq, gd_sum_elim, hspant, hA]
  have hc1 : gd (Sum.elim t (Sum.elim e f)) = Hq (V ⊓ W) *
      gd (Sum.elim (fun j => coprojU (V ⊓ W) (e j)) (fun l => coprojU (V ⊓ W) (f l))) := by
    have h0 := gd_sum_elim t (Sum.elim e f)
    have h1 : (fun x => coprojU (V ⊓ W) (Sum.elim e f x)) =
        Sum.elim (fun j => coprojU (V ⊓ W) (e j)) (fun l => coprojU (V ⊓ W) (f l)) := by
      funext x
      rcases x with j | l <;> rfl
    rw [h0, hspant, h1, hA]
  have hfis := gd_sum_le (fun j => coprojU (V ⊓ W) (e j)) (fun l => coprojU (V ⊓ W) (f l))
  calc Hq (V ⊓ W) * Hq (V ⊔ W) ≤ Hq (V ⊓ W) * gd (Sum.elim t (Sum.elim e f)) :=
        mul_le_mul_of_nonneg_left hbig hApos.le
    _ = Hq (V ⊓ W) * (Hq (V ⊓ W) *
          gd (Sum.elim (fun j => coprojU (V ⊓ W) (e j)) (fun l => coprojU (V ⊓ W) (f l)))) := by
        rw [hc1]
    _ ≤ Hq (V ⊓ W) * (Hq (V ⊓ W) * (gd (fun j => coprojU (V ⊓ W) (e j)) *
          gd (fun l => coprojU (V ⊓ W) (f l)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfis hApos.le) hApos.le
    _ = (Hq (V ⊓ W) * gd (fun j => coprojU (V ⊓ W) (e j))) *
          (Hq (V ⊓ W) * gd (fun l => coprojU (V ⊓ W) (f l))) := by ring
    _ = Hq V * Hq W := by rw [← hV1, ← hW1]

/-- The height data: the Gram determinant of a `ℤ`-basis of `V ∩ ℤ^m`. -/
def gramHeight : LocalCount.L4Plus.HeightData where
  H := fun {m} V => Hnat V
  one_le := fun {m} V => Hnat_pos V
  coord := fun {m} J => by
    show Hnat (E J) = 1
    have h : ((Hnat (E J) : ℕ) : ℚ) = 1 := by
      rw [Hnat_cast]
      exact Hq_E J
    exact_mod_cast h
  submod := fun {m} V W => by
    show Hnat (V ⊓ W) * Hnat (V ⊔ W) ≤ Hnat V * Hnat W
    have h : ((Hnat (V ⊓ W) : ℕ) : ℚ) * (Hnat (V ⊔ W) : ℕ) ≤ (Hnat V : ℕ) * (Hnat W : ℕ) := by
      rw [Hnat_cast, Hnat_cast, Hnat_cast, Hnat_cast]
      exact Hq_submod V W
    exact_mod_cast h

end LocalCount.Integration
