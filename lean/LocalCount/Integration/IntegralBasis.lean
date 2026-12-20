import LocalCount.Integration.GramAlg

/-!
# Track A, part 2: integral bases of the integer points of a rational subspace

`LamZ V` is the `ℤ`-module `V ∩ ℤ^m`. `IsLatBasis V c` says that the family `c` is a `ℤ`-basis of it.
We prove: existence; independence over `ℚ`; `#c = dim V`; the Gram determinant does not depend on
the basis; a basis of the integer points of `T ≤ V` extends to a basis of those of `V`, and the images
of the new vectors under the projection off `T` form a `ℤ`-basis of the quotient lattice; and the
coordinate subspaces `E J` have the standard basis.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- The `ℤ`-linear inclusion of integer vectors into rational vectors. -/
def toVecLin (m : ℕ) : IVec m →ₗ[ℤ] Vec m where
  toFun := toVec
  map_add' x y := by funext i; simp [toVec]
  map_smul' c x := by funext i; simp [toVec]

theorem toVecLin_apply (x : IVec m) : toVecLin m x = toVec x := rfl

theorem toVecLin_injective : Function.Injective (toVecLin m) := by
  intro x y h
  funext i
  have := congrFun h i
  simpa [toVecLin_apply, toVec] using this

theorem zsmul_vec (n : ℤ) (v : Vec m) : n • v = (n : ℚ) • v := by
  funext i
  simp [zsmul_eq_mul]

/-- The integer points `V ∩ ℤ^m` as a `ℤ`-submodule of `ℚ^m`. -/
def LamZ (V : Sub m) : Submodule ℤ (Vec m) :=
  Submodule.map (toVecLin m) (Submodule.comap (toVecLin m) (V.restrictScalars ℤ))

theorem mem_LamZ {V : Sub m} {v : Vec m} : v ∈ LamZ V ↔ v ∈ V ∧ ∃ z : IVec m, toVec z = v := by
  simp only [LamZ, Submodule.mem_map, Submodule.mem_comap, Submodule.restrictScalars_mem,
    toVecLin_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z, rfl⟩
  · rintro ⟨hv, z, rfl⟩
    exact ⟨z, hv, rfl⟩

theorem LamZ_mono {V W : Sub m} (h : V ≤ W) : LamZ V ≤ LamZ W := by
  intro v hv
  rw [mem_LamZ] at hv ⊢
  exact ⟨h hv.1, hv.2⟩

/-! ### Clearing denominators -/

theorem clear_den {ι : Type*} [Fintype ι] (g : ι → ℚ) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ i, ∃ z : ℤ, (d : ℚ) * g i = z := by
  classical
  refine ⟨∏ i, ((g i).den : ℤ), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    simp
  · intro i
    have hmem : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    rw [← Finset.mul_prod_erase Finset.univ (fun i => ((g i).den : ℤ)) hmem]
    refine ⟨(∏ j ∈ Finset.univ.erase i, ((g j).den : ℤ)) * (g i).num, ?_⟩
    have h : g i * ((g i).den : ℚ) = ((g i).num : ℚ) := Rat.mul_den_eq_num (g i)
    push_cast
    calc ((g i).den : ℚ) * (∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ)) * g i
        = (∏ j ∈ Finset.univ.erase i, ((g j).den : ℚ)) * (g i * ((g i).den : ℚ)) := by ring
      _ = _ := by rw [h]

theorem exists_int_smul (v : Vec m) : ∃ d : ℤ, d ≠ 0 ∧ ∃ z : IVec m, toVec z = (d : ℚ) • v := by
  obtain ⟨d, hd, h⟩ := clear_den (fun i : Fin m => v i)
  choose z hz using h
  refine ⟨d, hd, z, ?_⟩
  funext i
  simp only [toVec, Pi.smul_apply, smul_eq_mul]
  exact (hz i).symm

theorem LinearIndependent.rat_of_int {ι : Type*} [Fintype ι] {c : ι → Vec m}
    (h : LinearIndependent ℤ c) : LinearIndependent ℚ c := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  obtain ⟨d, hd, hz⟩ := clear_den g
  choose z hz' using hz
  have h1 : ∑ i, z i • c i = 0 := by
    have h2 : ∑ i, (z i : ℚ) • c i = 0 := by
      calc ∑ i, (z i : ℚ) • c i = ∑ i, ((d : ℚ) * g i) • c i :=
            Finset.sum_congr rfl fun i _ => by rw [hz' i]
        _ = (d : ℚ) • ∑ i, g i • c i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun i _ => by rw [mul_smul]
        _ = 0 := by rw [hg, smul_zero]
    calc ∑ i, z i • c i = ∑ i, (z i : ℚ) • c i :=
          Finset.sum_congr rfl fun i _ => zsmul_vec _ _
      _ = 0 := h2
  have h2 := h z h1
  intro i
  have h3 : (d : ℚ) * g i = 0 := by
    rw [hz' i]
    exact_mod_cast h2 i
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact absurd (by exact_mod_cast h4) hd
  · exact h4

theorem mem_span_rat_of_smul_mem {ι : Type*} [Fintype ι] {f : ι → Vec m} {v : Vec m} {d : ℤ}
    (hd : d ≠ 0) (hv : (d : ℚ) • v ∈ Submodule.span ℤ (Set.range f)) :
    v ∈ Submodule.span ℚ (Set.range f) := by
  obtain ⟨n, hn⟩ := mem_span_range_fun hv
  have hw : (d : ℚ) • v ∈ Submodule.span ℚ (Set.range f) := by
    rw [← hn]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [zsmul_vec]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have h2 := Submodule.smul_mem _ ((d : ℚ)⁻¹) hw
  rwa [smul_smul, inv_mul_cancel₀ hd', one_smul] at h2

theorem coeff_unique {ι : Type*} [Fintype ι] {c : ι → Vec m} (h : LinearIndependent ℤ c)
    {a b : ι → ℤ} (hab : ∑ i, (a i : ℚ) • c i = ∑ i, (b i : ℚ) • c i) : a = b := by
  funext i
  have h1 : ∑ i, (a i - b i) • c i = 0 := by
    calc ∑ i, (a i - b i) • c i = ∑ i, ((a i - b i : ℤ) : ℚ) • c i :=
          Finset.sum_congr rfl fun i _ => zsmul_vec _ _
      _ = ∑ i, (a i : ℚ) • c i - ∑ i, (b i : ℚ) • c i := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [Int.cast_sub, sub_smul]
      _ = 0 := by rw [hab, sub_self]
  have h2 := Fintype.linearIndependent_iff.1 h (fun i => a i - b i) h1 i
  have h3 : a i - b i = 0 := h2
  omega

/-! ### Integral bases -/

/-- `c` is a `ℤ`-basis of the integer points of `V`. -/
def IsLatBasis {ι : Type*} (V : Sub m) (c : ι → Vec m) : Prop :=
  LinearIndependent ℤ c ∧ Submodule.span ℤ (Set.range c) = LamZ V

namespace IsLatBasis

variable {ι : Type*} [Fintype ι] {V : Sub m} {c : ι → Vec m}

theorem mem (h : IsLatBasis V c) (i : ι) : c i ∈ LamZ V := by
  rw [← h.2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem mem_V (h : IsLatBasis V c) (i : ι) : c i ∈ V := (mem_LamZ.1 (h.mem i)).1

theorem indep_rat (h : IsLatBasis V c) : LinearIndependent ℚ c := LinearIndependent.rat_of_int h.1

theorem span_rat (h : IsLatBasis V c) : Submodule.span ℚ (Set.range c) = V := by
  apply le_antisymm
  · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h.mem_V i)
  · intro v hv
    obtain ⟨d, hd, z, hz⟩ := exists_int_smul v
    refine mem_span_rat_of_smul_mem hd ?_
    rw [h.2]
    exact mem_LamZ.2 ⟨Submodule.smul_mem _ _ hv, z, hz⟩

theorem card_eq (h : IsLatBasis V c) : Fintype.card ι = dim V := by
  have h1 := finrank_span_eq_card h.indep_rat
  rw [h.span_rat] at h1
  exact h1.symm

end IsLatBasis

theorem det_intCast {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℤ) :
    (Matrix.of fun j i => (P j i : ℚ)).det = (P.det : ℚ) := by
  have h := (Int.castRingHom ℚ).map_det P
  first
    | exact h.symm
    | (simpa [RingHom.mapMatrix_apply] using h.symm)

theorem IsLatBasis.gd_eq_same {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Sub m}
    {c c' : ι → Vec m} (h : IsLatBasis V c) (h' : IsLatBasis V c') : gd c' = gd c := by
  have hP : ∀ j, ∃ g : ι → ℤ, c' j = ∑ i, (g i : ℚ) • c i := by
    intro j
    have hj : c' j ∈ Submodule.span ℤ (Set.range c) := by
      rw [h.2]
      exact h'.mem j
    obtain ⟨g, hg⟩ := mem_span_range_fun hj
    refine ⟨g, ?_⟩
    rw [← hg]
    exact Finset.sum_congr rfl fun i _ => zsmul_vec _ _
  have hQ : ∀ j, ∃ g : ι → ℤ, c j = ∑ i, (g i : ℚ) • c' i := by
    intro j
    have hj : c j ∈ Submodule.span ℤ (Set.range c') := by
      rw [h'.2]
      exact h.mem j
    obtain ⟨g, hg⟩ := mem_span_range_fun hj
    refine ⟨g, ?_⟩
    rw [← hg]
    exact Finset.sum_congr rfl fun i _ => zsmul_vec _ _
  choose P hP using hP
  choose Q hQ using hQ
  have key : ∀ j, c' j = ∑ l, ((∑ i, P j i * Q i l : ℤ) : ℚ) • c' l := by
    intro j
    calc c' j = ∑ i, (P j i : ℚ) • c i := hP j
      _ = ∑ i, (P j i : ℚ) • ∑ l, (Q i l : ℚ) • c' l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hQ i]
      _ = ∑ i, ∑ l, ((P j i * Q i l : ℤ) : ℚ) • c' l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [smul_smul, Int.cast_mul]
      _ = ∑ l, ∑ i, ((P j i * Q i l : ℤ) : ℚ) • c' l := Finset.sum_comm
      _ = ∑ l, ((∑ i, P j i * Q i l : ℤ) : ℚ) • c' l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_smul, Int.cast_sum]
  have hPQ : ∀ j l, (∑ i, P j i * Q i l) = if j = l then 1 else 0 := by
    intro j l
    have h2 : (fun l => ∑ i, P j i * Q i l) = fun l => if j = l then (1 : ℤ) else 0 := by
      apply coeff_unique h'.1
      show ∑ l, ((∑ i, P j i * Q i l : ℤ) : ℚ) • c' l =
        ∑ l, (((if j = l then 1 else 0 : ℤ)) : ℚ) • c' l
      rw [← key j]
      simp [ite_smul]
    exact congrFun h2 l
  have hmat : (Matrix.of P : Matrix ι ι ℤ) * (Matrix.of Q : Matrix ι ι ℤ) = 1 := by
    ext j l
    simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply]
    exact hPQ j l
  have hdet1 : (Matrix.of P : Matrix ι ι ℤ).det * (Matrix.of Q : Matrix ι ι ℤ).det = 1 := by
    rw [← Matrix.det_mul, hmat, Matrix.det_one]
  have hsq : (Matrix.of P : Matrix ι ι ℤ).det ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet1 with h1 | h1 <;> rw [h1] <;> norm_num
  have hw : ∀ j, c' j = ∑ i, (Matrix.of fun j i => (((Matrix.of P : Matrix ι ι ℤ) j i : ℤ) : ℚ)) j i • c i := by
    intro j
    rw [hP j]
    simp only [Matrix.of_apply]
  have h3 := gd_transform c c' (Matrix.of fun j i => (((Matrix.of P : Matrix ι ι ℤ) j i : ℤ) : ℚ)) hw
  rw [h3, det_intCast (Matrix.of P), ← Int.cast_pow, hsq]
  simp

theorem IsLatBasis.gd_eq {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    {V : Sub m} {c : ι → Vec m} {c' : ι' → Vec m} (h : IsLatBasis V c) (h' : IsLatBasis V c') :
    gd c' = gd c := by
  have hcard : Fintype.card ι = Fintype.card ι' := h.card_eq.trans h'.card_eq.symm
  let e : ι ≃ ι' := Fintype.equivOfCardEq hcard
  have h'' : IsLatBasis V (fun i => c' (e i)) := by
    refine ⟨h'.1.comp _ e.injective, ?_⟩
    have : (fun i => c' (e i)) = c' ∘ e := rfl
    rw [this, e.surjective.range_comp]
    exact h'.2
  rw [← gd_equiv e c']
  exact h.gd_eq_same h''

/-! ### Existence -/

theorem basis_map_family {M0 M1 : Type*} [AddCommGroup M0] [AddCommGroup M1] {N : Submodule ℤ M0} {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ N)
    (φ : M0 →ₗ[ℤ] M1) (hφ : Function.Injective φ) :
    LinearIndependent ℤ (fun i => φ (B i : M0)) ∧
      Submodule.span ℤ (Set.range fun i => φ (B i : M0)) = N.map φ := by
  refine ⟨?_, ?_⟩
  · have h := B.linearIndependent.map' (φ ∘ₗ N.subtype) (by
      rw [LinearMap.ker_eq_bot]
      intro x y hxy
      exact Subtype.ext (hφ hxy))
    exact h
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact Submodule.mem_map_of_mem (B i).2
    · rintro y ⟨x, hx, rfl⟩
      have h := B.sum_repr ⟨x, hx⟩
      have h2 : x = ∑ i, (B.repr ⟨x, hx⟩ i) • (B i : M0) := by
        have h5 := congrArg (fun z : N => (z : M0)) h
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h5
        exact h5.symm
      rw [h2, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem basis_family {N : Submodule ℤ (Vec m)} {ι : Type*} [Fintype ι] (B : Module.Basis ι ℤ N) :
    LinearIndependent ℤ (fun i => (B i : Vec m)) ∧
      Submodule.span ℤ (Set.range fun i => (B i : Vec m)) = N := by
  have h := basis_map_family B LinearMap.id Function.injective_id
  simpa using h

theorem exists_isLatBasis_aux (V : Sub m) : ∃ (k : ℕ) (c : Fin k → Vec m), IsLatBasis V c := by
  obtain ⟨k, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin m))
    (Submodule.comap (toVecLin m) (V.restrictScalars ℤ))
  obtain ⟨h1, h2⟩ := basis_map_family B (toVecLin m) toVecLin_injective
  exact ⟨k, fun i => toVecLin m (B i : IVec m), h1, h2⟩

theorem exists_isLatBasis (V : Sub m) : ∃ c : Fin (dim V) → Vec m, IsLatBasis V c := by
  obtain ⟨k, c, hc⟩ := exists_isLatBasis_aux V
  have hk : k = dim V := by simpa using hc.card_eq
  subst hk
  exact ⟨c, hc⟩

/-- A chosen integral basis. -/
def basisOf (V : Sub m) : Fin (dim V) → Vec m := Classical.choose (exists_isLatBasis V)

theorem isLatBasis_basisOf (V : Sub m) : IsLatBasis V (basisOf V) :=
  Classical.choose_spec (exists_isLatBasis V)

/-- The Gram determinant of the integer points of `V`. -/
def Hq (V : Sub m) : ℚ := gd (basisOf V)

theorem IsLatBasis.gd_eq_Hq {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Sub m} {c : ι → Vec m}
    (h : IsLatBasis V c) : gd c = Hq V :=
  (isLatBasis_basisOf V).gd_eq h

theorem Hq_pos (V : Sub m) : 0 < Hq V :=
  gd_pos (isLatBasis_basisOf V).indep_rat

theorem gd_int {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → Vec m)
    (h : ∀ i, ∃ z : IVec m, toVec z = c i) : ∃ n : ℤ, gd c = n := by
  choose z hz using h
  refine ⟨(Matrix.of fun i j => ∑ k, z i k * z j k).det, ?_⟩
  rw [← det_intCast]
  unfold gd
  congr 1
  ext i j
  simp only [Gm, Matrix.of_apply]
  rw [← hz i, ← hz j]
  simp [dot, toVec]

theorem Hq_int (V : Sub m) : ∃ n : ℤ, Hq V = n :=
  gd_int _ fun i => (mem_LamZ.1 ((isLatBasis_basisOf V).mem i)).2

/-- The Gram determinant as an integer. -/
def Hz (V : Sub m) : ℤ := Classical.choose (Hq_int V)

theorem Hq_eq_Hz (V : Sub m) : Hq V = (Hz V : ℚ) := Classical.choose_spec (Hq_int V)

theorem Hz_pos (V : Sub m) : 0 < Hz V := by
  have h := Hq_pos V
  rw [Hq_eq_Hz] at h
  exact_mod_cast h

/-- The Gram determinant as a natural number. -/
def Hnat (V : Sub m) : ℕ := (Hz V).toNat

theorem Hnat_cast (V : Sub m) : ((Hnat V : ℕ) : ℚ) = Hq V := by
  have h := Hz_pos V
  have h2 : (((Hz V).toNat : ℕ) : ℤ) = Hz V := Int.toNat_of_nonneg h.le
  rw [Hq_eq_Hz, Hnat]
  exact_mod_cast h2

theorem Hnat_pos (V : Sub m) : 0 < Hnat V := by
  have h := Hz_pos V
  unfold Hnat
  omega

/-! ### Extension of bases and the quotient lattice -/

/-- `coprojU T` as a `ℤ`-linear map. -/
def coprojZ (T : Sub m) : Vec m →ₗ[ℤ] Vec m := (coprojU T).restrictScalars ℤ

theorem coprojZ_apply (T : Sub m) (x : Vec m) : coprojZ T x = coprojU T x := rfl

/-- The quotient lattice `q_T Λ(V)`. -/
def QZ (T V : Sub m) : Submodule ℤ (Vec m) := Submodule.map (coprojZ T) (LamZ V)

theorem coprojU_of_mem_orth {T : Sub m} {x : Vec m} (hx : x ∈ orth T) : coprojU T x = x := by
  rw [coprojU_apply, projU_eq_zero_iff.2 hx, sub_zero]

theorem exists_extend {T V : Sub m} (hTV : T ≤ V) {r : ℕ} {t : Fin r → Vec m}
    (ht : IsLatBasis T t) :
    ∃ (s : ℕ) (e : Fin s → Vec m), IsLatBasis V (Sum.elim t e) ∧
      LinearIndependent ℤ (fun j => coprojU T (e j)) ∧
      Submodule.span ℤ (Set.range fun j => coprojU T (e j)) = QZ T V := by
  obtain ⟨c, hc⟩ := exists_isLatBasis V
  have hQspan : QZ T V = Submodule.span ℤ (Set.range fun i => coprojU T (c i)) := by
    rw [QZ, ← hc.2, Submodule.map_span, ← Set.range_comp]
    try rfl
  have hfg : (QZ T V).FG := by
    rw [hQspan]
    exact Submodule.fg_span (Set.finite_range _)
  haveI : Module.Finite ℤ (QZ T V) := Module.Finite.iff_fg.2 hfg
  haveI : Module.IsTorsionFree ℤ (QZ T V) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun r x hx => ?_
    have h0 := congrArg Subtype.val hx
    have h1 : (r : ℚ) • (x : Vec m) = 0 := by
      rw [← zsmul_vec]
      simpa using h0
    rcases smul_eq_zero.1 h1 with h | h
    · left
      exact_mod_cast h
    · right
      exact Subtype.ext h
  haveI : Module.Free ℤ (QZ T V) := inferInstance
  let B : Module.Basis (Fin (Module.finrank ℤ (QZ T V))) ℤ (QZ T V) := Module.finBasis ℤ (QZ T V)
  obtain ⟨hfi, hfs⟩ := basis_family B
  have hmemQ : ∀ j, (B j : Vec m) ∈ QZ T V := fun j => (B j).2
  choose e heV heB using fun j => Submodule.mem_map.1 (hmemQ j)
  have hf : (fun j => coprojU T (e j)) = fun j => (B j : Vec m) := by
    funext j
    exact heB j
  rw [← hf] at hfi hfs
  refine ⟨Module.finrank ℤ (QZ T V), e, ⟨?_, ?_⟩, hfi, hfs⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [Sum.elim_inl, Sum.elim_inr] at hg
    have h1 := congrArg (coprojZ T) hg
    rw [map_add, map_sum, map_sum, map_zero] at h1
    have h2 : ∑ i, coprojZ T (g (Sum.inl i) • t i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [map_smul]
      have : coprojZ T (t i) = 0 := coprojU_eq_zero_iff.2 (ht.mem_V i)
      rw [this, smul_zero]
    rw [h2, zero_add] at h1
    have h3 : ∑ j, g (Sum.inr j) • coprojU T (e j) = 0 := by
      rw [← h1]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl
    have h4 := Fintype.linearIndependent_iff.1 hfi _ h3
    have h5 : ∑ i, g (Sum.inl i) • t i = 0 := by
      have : ∑ j, g (Sum.inr j) • e j = 0 := by
        have h6 : ∀ j, g (Sum.inr j) = 0 := h4
        simp [h6]
      rwa [this, add_zero] at hg
    have h7 := Fintype.linearIndependent_iff.1 ht.1 _ h5
    intro x
    rcases x with i | j
    · exact h7 i
    · exact h4 j
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      rcases x with i | j
      · exact LamZ_mono hTV (ht.mem i)
      · exact heV j
    · intro x hx
      have hqx : coprojU T x ∈ Submodule.span ℤ (Set.range fun j => coprojU T (e j)) := by
        rw [hfs]
        exact Submodule.mem_map.2 ⟨x, hx, rfl⟩
      obtain ⟨g, hg⟩ := mem_span_range_fun hqx
      have hy : x - ∑ j, g j • e j ∈ LamZ V :=
        Submodule.sub_mem _ hx (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (heV j))
      have hyT : x - ∑ j, g j • e j ∈ T := by
        rw [← coprojU_eq_zero_iff]
        have : coprojU T (∑ j, g j • e j) = ∑ j, g j • coprojU T (e j) := by
          show coprojZ T (∑ j, g j • e j) = ∑ j, g j • coprojU T (e j)
          rw [map_sum]
          exact Finset.sum_congr rfl fun j _ => map_zsmul (coprojZ T) (g j) (e j)
        rw [map_sub, this, hg, sub_self]
      have hyZ : x - ∑ j, g j • e j ∈ LamZ T := mem_LamZ.2 ⟨hyT, (mem_LamZ.1 hy).2⟩
      rw [← ht.2] at hyZ
      have h1 : x - ∑ j, g j • e j ∈ Submodule.span ℤ (Set.range (Sum.elim t e)) :=
        Submodule.span_mono (by
          rintro _ ⟨i, rfl⟩
          exact ⟨Sum.inl i, rfl⟩) hyZ
      have h2 : ∑ j, g j • e j ∈ Submodule.span ℤ (Set.range (Sum.elim t e)) :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
      have := Submodule.add_mem _ h1 h2
      rwa [sub_add_cancel] at this

end LocalCount.Integration
