import LocalCount.Integration.QuotientVolume
import LocalCount.L4Plus.DualInputs

/-!
# Track A, part 5: the dual volume identity for `gramHeight`

With `f = q_T e` the basis of the quotient lattice from part 4 and `A` its Gram matrix, the dual
basis `f* = A⁻¹ f` (inside `V ∩ T^⊥`) is a `ℤ`-basis of `A(V) ∩ (V ∩ T^⊥)`, and `gd f* = 1 / gd f`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

theorem mem_D2Lam {V : Sub m} {b : Vec m} : b ∈ LocalCount.L4Plus.D2.Lam V ↔ b ∈ LamZ V := by
  rw [mem_LamZ]
  constructor
  · rintro ⟨hb, h⟩
    choose z hz using h
    exact ⟨hb, z, funext fun i => (hz i).symm⟩
  · rintro ⟨hb, z, rfl⟩
    exact ⟨hb, fun i => ⟨z i, rfl⟩⟩

theorem dot_coprojU_of_orth {T : Sub m} {z : Vec m} (hzo : z ∈ orth T) (x : Vec m) :
    dot z (coprojU T x) = dot z x := by
  rw [coprojU_apply, dot_sub_right]
  have : dot z (projU T x) = 0 := by
    rw [dot_comm]
    exact mem_orth.1 hzo _ (projU_mem T x)
  rw [this, sub_zero]

theorem mem_Adual_iff {T V : Sub m} {t : Fin (dim T) → Vec m} {s : ℕ} {e : Fin s → Vec m}
    (ht : IsLatBasis T t) (hVe : IsLatBasis V (Sum.elim t e)) {z : Vec m} (hzV : z ∈ V)
    (hzo : z ∈ orth T) :
    z ∈ LocalCount.L4Plus.D2.Adual V ↔ ∀ j, ∃ n : ℤ, dot z (coprojU T (e j)) = n := by
  constructor
  · rintro ⟨-, h⟩ j
    obtain ⟨n, hn⟩ := h (e j) (mem_D2Lam.2 (hVe.mem (Sum.inr j)))
    exact ⟨n, by rw [dot_coprojU_of_orth hzo]; exact hn⟩
  · intro h
    refine ⟨hzV, ?_⟩
    intro b hb
    have hb' := mem_D2Lam.1 hb
    rw [← hVe.2] at hb'
    obtain ⟨g, hg⟩ := mem_span_range_fun hb'
    have hx : ∀ x, ∃ n : ℤ, dot z (Sum.elim t e x) = n := by
      rintro (i | j)
      · refine ⟨0, ?_⟩
        have h0 : dot z (t i) = 0 := by
          rw [dot_comm]
          exact mem_orth.1 hzo (t i) (ht.mem_V i)
        simpa using h0
      · obtain ⟨n, hn⟩ := h j
        exact ⟨n, by rw [← dot_coprojU_of_orth hzo]; exact hn⟩
    choose nn hnn using hx
    refine ⟨∑ x, g x * nn x, ?_⟩
    have h1 : ∑ x, g x • Sum.elim t e x = ∑ x, (g x : ℚ) • Sum.elim t e x :=
      Finset.sum_congr rfl fun x _ => zsmul_vec _ _
    rw [← hg, h1, dot_sum_right]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [hnn x]

/-- **The dual volume identity** for the Gram height. -/
theorem dual_vol_gram : LocalCount.L4Plus.D2.DualVolIdentity gramHeight := by
  intro m T V hTV
  obtain ⟨t, e, ht, hVe, hfi, hfs, hliq, hspq, hHq⟩ := exists_quot_data hTV
  have hpos : 0 < gd (fun j => coprojU T (e j)) := gd_pos hliq
  obtain ⟨B, hAB, hBA⟩ : ∃ B : Matrix (Fin (dim (V ⊓ orth T))) (Fin (dim (V ⊓ orth T))) ℚ,
      Gm (fun j => coprojU T (e j)) * B = 1 ∧ B * Gm (fun j => coprojU T (e j)) = 1 := by
    have hu : IsUnit (Gm (fun j => coprojU T (e j))).det := isUnit_iff_ne_zero.2 hpos.ne'
    exact ⟨_, Matrix.mul_nonsing_inv _ hu, Matrix.nonsing_inv_mul _ hu⟩
  -- the dual basis
  obtain ⟨fs, hfsdef⟩ : ∃ fs : Fin (dim (V ⊓ orth T)) → Vec m,
      ∀ i, fs i = ∑ l, B i l • coprojU T (e l) := ⟨_, fun i => rfl⟩
  have hdual : ∀ i j, dot (fs i) (coprojU T (e j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hfsdef i, dot_sum_left]
    have h1 : ∑ l, B i l * dot (coprojU T (e l)) (coprojU T (e j)) = (B * Gm (fun j => coprojU T (e j))) i j := by
      simp only [Matrix.mul_apply, Gm, Matrix.of_apply]
    rw [h1, hBA, Matrix.one_apply]
  have hfs_mem : ∀ i, fs i ∈ Submodule.span ℚ (Set.range fun j => coprojU T (e j)) := by
    intro i
    rw [hfsdef i]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hf_rep : ∀ j, coprojU T (e j) = ∑ i, Gm (fun j => coprojU T (e j)) j i • fs i := by
    intro j
    calc coprojU T (e j) = ∑ l, (1 : Matrix (Fin (dim (V ⊓ orth T))) (Fin (dim (V ⊓ orth T))) ℚ) j l • coprojU T (e l) := by
          simp [Matrix.one_apply]
      _ = ∑ l, (Gm (fun j => coprojU T (e j)) * B) j l • coprojU T (e l) := by rw [hAB]
      _ = ∑ l, (∑ i, Gm (fun j => coprojU T (e j)) j i * B i l) • coprojU T (e l) := by
          simp only [Matrix.mul_apply]
      _ = ∑ l, ∑ i, (Gm (fun j => coprojU T (e j)) j i * B i l) • coprojU T (e l) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_smul
      _ = ∑ i, ∑ l, (Gm (fun j => coprojU T (e j)) j i * B i l) • coprojU T (e l) :=
          Finset.sum_comm
      _ = ∑ i, Gm (fun j => coprojU T (e j)) j i • fs i :=
          Finset.sum_congr rfl fun i _ => by
            rw [hfsdef i, Finset.smul_sum]
            exact Finset.sum_congr rfl fun l _ => by rw [smul_smul]
  have hfs_li : LinearIndependent ℚ fs := by
    rw [Fintype.linearIndependent_iff]
    intro γ hγ j
    have h1 := congrArg (fun v => dot v (coprojU T (e j))) hγ
    simp only [dot_sum_left, dot_smul_left, hdual, dot_zero_left'] at h1
    simpa using h1
  have hfsX : ∀ i, fs i ∈ V ⊓ orth T := fun i => by
    have h := hfs_mem i
    rwa [hspq] at h
  have hle : Submodule.span ℚ (Set.range fun j => coprojU T (e j)) ≤
      Submodule.span ℚ (Set.range fs) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    show coprojU T (e j) ∈ Submodule.span ℚ (Set.range fs)
    rw [hf_rep j]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfs_span : Submodule.span ℚ (Set.range fs) = V ⊓ orth T := by
    apply le_antisymm
    · exact Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hfsX i)
    · intro x hx
      rw [← hspq] at hx
      exact hle hx
  refine ⟨fs, hfs_li, hfs_span, ?_, ?_⟩
  · -- the integral span
    ext y
    rw [SetLike.mem_coe]
    constructor
    · intro hy
      obtain ⟨g, hg⟩ := mem_span_range_fun hy
      have hyX : y ∈ V ⊓ orth T := by
        rw [← hfs_span, ← hg]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [zsmul_vec]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨hyV, hyo⟩ := Submodule.mem_inf.1 hyX
      refine ⟨(mem_Adual_iff ht hVe hyV hyo).2 fun j => ⟨g j, ?_⟩, hyX⟩
      rw [← hg]
      have h1 : ∑ i, g i • fs i = ∑ i, (g i : ℚ) • fs i :=
        Finset.sum_congr rfl fun i _ => zsmul_vec _ _
      rw [h1, dot_sum_left]
      simp only [hdual]
      simp
    · rintro ⟨hyA, hyX⟩
      obtain ⟨hyV, hyo⟩ := Submodule.mem_inf.1 hyX
      have hy' : y ∈ Submodule.span ℚ (Set.range fs) := by rw [hfs_span]; exact hyX
      obtain ⟨γ, hγ⟩ := mem_span_range_fun hy'
      have hint := (mem_Adual_iff ht hVe hyV hyo).1 hyA
      choose nn hnn using hint
      have hγn : ∀ j, γ j = (nn j : ℚ) := by
        intro j
        rw [← hnn j, ← hγ, dot_sum_left]
        simp only [hdual]
        simp
      rw [← hγ]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [hγn i, ← zsmul_vec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · -- the determinant
    have h1 : gd fs = B.det ^ 2 * gd (fun j => coprojU T (e j)) :=
      gd_transform _ fs B hfsdef
    have h2 : B.det * gd (fun j => coprojU T (e j)) = 1 := by
      have h7 := congrArg Matrix.det hBA
      rw [Matrix.det_mul, Matrix.det_one] at h7
      exact h7
    have hq : gd (fun j => coprojU T (e j)) = Hq V / Hq T := by
      rw [hHq]
      field_simp [(Hq_pos T).ne']
    have h3 : gd fs = Hq T / Hq V := by
      have h4 : gd fs = B.det := by
        rw [h1]
        calc B.det ^ 2 * gd (fun j => coprojU T (e j))
            = B.det * (B.det * gd (fun j => coprojU T (e j))) := by ring
          _ = B.det := by rw [h2, mul_one]
      have h5 : B.det = 1 / gd (fun j => coprojU T (e j)) := eq_div_of_mul_eq hpos.ne' h2
      rw [h4, h5, hq, one_div, inv_div]
    have h6 : gd fs = (Hnat T : ℚ) / (Hnat V : ℚ) := by rw [h3, Hnat_cast, Hnat_cast]
    show (((gd fs : ℚ)) : ℝ) =
      Real.exp (2 * (Real.log (Hnat T) / 2 - Real.log (Hnat V) / 2))
    rw [exp_ld_sub _ _ (Hnat_pos T) (Hnat_pos V), h6]
    simp [Rat.cast_div]

end LocalCount.Integration
