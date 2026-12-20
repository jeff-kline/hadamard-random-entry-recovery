import LocalCount.Integration.GramHeight
import LocalCount.L4Plus.Inputs

/-!
# Track A, part 4: the quotient volume identity for `gramHeight`

For `T ≤ V`, a `ℤ`-basis `t` of the integer points of `T` extends by vectors `e` to a basis of those
of `V`; the projections `q_T e` form a basis of the quotient lattice, and the Schur complement gives
`gd (q_T e) = H V / H T`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- Bases adapted to `T ≤ V`, with all the facts about the projected family. -/
theorem exists_quot_data {T V : Sub m} (hTV : T ≤ V) :
    ∃ (t : Fin (dim T) → Vec m) (e : Fin (dim (V ⊓ orth T)) → Vec m),
      IsLatBasis T t ∧ IsLatBasis V (Sum.elim t e) ∧
      LinearIndependent ℤ (fun j => coprojU T (e j)) ∧
      Submodule.span ℤ (Set.range fun j => coprojU T (e j)) = QZ T V ∧
      LinearIndependent ℚ (fun j => coprojU T (e j)) ∧
      Submodule.span ℚ (Set.range fun j => coprojU T (e j)) = V ⊓ orth T ∧
      Hq V = Hq T * gd (fun j => coprojU T (e j)) := by
  obtain ⟨t, ht⟩ := exists_isLatBasis T
  obtain ⟨s, e, hVe, hfi, hfs⟩ := exists_extend hTV ht
  have hfX : ∀ j, coprojU T (e j) ∈ V ⊓ orth T := fun j => by
    refine Submodule.mem_inf.2 ⟨?_, coprojU_mem_orth T _⟩
    rw [coprojU_apply]
    exact V.sub_mem (hVe.mem_V (Sum.inr j)) (hTV (projU_mem T _))
  have hliq : LinearIndependent ℚ (fun j => coprojU T (e j)) := LinearIndependent.rat_of_int hfi
  have hspq : Submodule.span ℚ (Set.range fun j => coprojU T (e j)) = V ⊓ orth T := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hfX j)
    · intro x hx
      obtain ⟨hxV, hxo⟩ := Submodule.mem_inf.1 hx
      obtain ⟨d, hd, z, hz⟩ := exists_int_smul x
      refine mem_span_rat_of_smul_mem hd ?_
      rw [hfs]
      have hdx : (d : ℚ) • x ∈ LamZ V := mem_LamZ.2 ⟨V.smul_mem _ hxV, z, hz⟩
      refine Submodule.mem_map.2 ⟨(d : ℚ) • x, hdx, ?_⟩
      show coprojU T ((d : ℚ) • x) = (d : ℚ) • x
      rw [map_smul, coprojU_of_mem_orth hxo]
  have hs : s = dim (V ⊓ orth T) := by
    have h1 := finrank_span_eq_card hliq
    rw [hspq] at h1
    show s = Module.finrank ℚ ↥(V ⊓ orth T)
    simpa using h1.symm
  subst hs
  refine ⟨t, e, ht, hVe, hfi, hfs, hliq, hspq, ?_⟩
  rw [← hVe.gd_eq_Hq, gd_sum_elim, ht.span_rat, ht.gd_eq_Hq]

theorem exp_ld_sub (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    Real.exp (2 * (Real.log a / 2 - Real.log b / 2)) = (a : ℝ) / b := by
  have h1 : 2 * (Real.log a / 2 - Real.log b / 2) = Real.log a - Real.log b := by ring
  rw [h1, Real.exp_sub, Real.exp_log (by exact_mod_cast ha), Real.exp_log (by exact_mod_cast hb)]

theorem Q_eq_QZ (T V : Sub m) : LocalCount.L4Plus.Q T V = (QZ T V : Set (Vec m)) := by
  ext y
  simp only [LocalCount.L4Plus.Q, Set.mem_image, SetLike.mem_coe, QZ, Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_LamZ.2 hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, mem_LamZ.1 hx, rfl⟩

theorem QZ_le {T V : Sub m} (hTV : T ≤ V) : (QZ T V : Set (Vec m)) ⊆ ((V ⊓ orth T : Sub m) : Set (Vec m)) := by
  intro y hy
  have hy' : y ∈ QZ T V := hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy'
  show coprojU T x ∈ V ⊓ orth T
  refine Submodule.mem_inf.2 ⟨?_, coprojU_mem_orth T _⟩
  rw [coprojU_apply]
  exact V.sub_mem (mem_LamZ.1 hx).1 (hTV (projU_mem T _))

/-- **The quotient volume identity** for the Gram height. -/
theorem quot_vol_gram : LocalCount.L4Plus.QuotVol gramHeight := by
  intro m T V hTV
  obtain ⟨t, e, ht, hVe, hfi, hfs, hliq, hspq, hHq⟩ := exists_quot_data hTV
  refine ⟨fun j => coprojU T (e j), hliq, hspq, ?_, ?_⟩
  · rw [hfs, Q_eq_QZ]
    exact (Set.inter_eq_left.2 (QZ_le hTV)).symm
  · have hq : gd (fun j => coprojU T (e j)) = Hq V / Hq T := by
      rw [hHq]
      field_simp [(Hq_pos T).ne']
    have hq' : gd (fun j => coprojU T (e j)) = (Hnat V : ℚ) / (Hnat T : ℚ) := by
      rw [hq, Hnat_cast, Hnat_cast]
    show (((gd (fun j => coprojU T (e j)) : ℚ)) : ℝ) =
      Real.exp (2 * (Real.log (Hnat V) / 2 - Real.log (Hnat T) / 2))
    rw [exp_ld_sub _ _ (Hnat_pos V) (Hnat_pos T), hq']
    simp [Rat.cast_div]

end LocalCount.Integration
