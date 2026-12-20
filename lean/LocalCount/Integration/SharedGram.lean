import LocalCount.Integration.IntegralBasis
import LocalCount.Integration.EuclideanImage
import LocalCount.L4Plus.Inputs

/-!
# Track B, part 2: the shared Gram determinant bound

If `Lower G B a`, then any `k` linearly independent rational vectors of `G` have Gram determinant at
least `exp (2 k a)`. The proof writes the vectors in the integer basis supplied by `Vol` on their span.
Both the ball estimate and the catalogue stability hypothesis follow from this single bound.
-/

open LocalCount.Level LocalCount.L4Plus.Proj LocalCount.L4Plus

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- A nonzero Gram determinant gives independence over `ℚ`. -/
theorem linIndep_of_gd_ne_zero {k : ℕ} {u : Fin k → Vec m} (h : gd u ≠ 0) :
    LinearIndependent ℚ u := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : (Gm u).mulVec c = 0 := by
    funext i
    have h2 := dot_sum_right Finset.univ c u (u i)
    rw [hc] at h2
    have h3 : dot (u i) 0 = 0 := by simp [dot]
    rw [h3] at h2
    change ∑ j, dot (u i) (u j) * c j = 0
    calc ∑ j, dot (u i) (u j) * c j = ∑ j, c j * dot (u i) (u j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
      _ = 0 := h2.symm
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero (show (Gm u).det ≠ 0 from h) h1
  intro i
  exact congrFun h4 i

/-- **Shared lemma.** From `Lower G B a`: `k` independent rational vectors of `G` have Gram
determinant at least `exp (2 k a)`. -/
theorem shared_gram {G : Set (Vec m)} {B : Sub m} {a : ℝ} (hL : Lower G B a) {k : ℕ}
    (u : Fin k → Vec m) (hu : LinearIndependent ℚ u) (hG : ∀ i, u i ∈ G) :
    Real.exp (2 * k * a) ≤ ((gd u : ℚ) : ℝ) := by
  classical
  obtain ⟨hGB, hLall⟩ := hL
  obtain ⟨X, hXdef⟩ : ∃ X : Sub m, X = Submodule.span ℚ (Set.range u) := ⟨_, rfl⟩
  have hXB : X ≤ B := by
    rw [hXdef, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hGB (hG i)
  have hdim : dim X = k := by
    rw [hXdef]
    unfold dim
    rw [finrank_span_eq_card hu]
    simp
  obtain ⟨t, ⟨b, hbli, hbspan, hbZ, hbdet⟩, hta⟩ := hLall X hXB
  have hmem : ∀ i, u i ∈ Submodule.span ℤ (Set.range b) := by
    intro i
    have hx : u i ∈ (X : Set (Vec m)) := by
      rw [hXdef]
      exact Submodule.subset_span ⟨i, rfl⟩
    have h2 : u i ∈ G ∩ (X : Set (Vec m)) := ⟨hG i, hx⟩
    rw [← hbZ] at h2
    exact h2
  choose c hc using fun i => mem_span_range_fun (hmem i)
  let e : Fin k ≃ Fin (dim X) := finCongr hdim.symm
  let b' : Fin k → Vec m := fun j => b (e j)
  let P : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun i j => c i (e j)
  let M : Matrix (Fin k) (Fin k) ℚ := Matrix.of fun i j => ((P i j : ℤ) : ℚ)
  have hw : ∀ i, u i = ∑ j, M i j • b' j := by
    intro i
    calc u i = ∑ l, c i l • b l := (hc i).symm
      _ = ∑ j, c i (e j) • b (e j) := (Equiv.sum_comp e (fun l => c i l • b l)).symm
      _ = ∑ j, M i j • b' j := Finset.sum_congr rfl fun j _ => (zsmul_vec _ _)
  have hgu : gd u = M.det ^ 2 * gd b' := gd_transform b' u M hw
  have hM : M.det = (P.det : ℚ) := det_intCast P
  have hpos_u : 0 < gd u := gd_pos hu
  have hb'li : LinearIndependent ℚ b' := hbli.comp e e.injective
  have hpos_b' : 0 < gd b' := gd_pos hb'li
  have hPne : P.det ≠ 0 := by
    intro h0
    rw [hgu, hM, h0] at hpos_u
    simp at hpos_u
  have h1 : (1 : ℤ) ≤ P.det ^ 2 := by
    have : 0 < P.det ^ 2 := by positivity
    linarith
  have h1q : (1 : ℚ) ≤ (P.det : ℚ) ^ 2 := by exact_mod_cast h1
  have hle : gd b' ≤ gd u := by
    rw [hgu, hM]
    exact le_mul_of_one_le_left hpos_b'.le h1q
  have hgb' : gd b' = gd b := gd_equiv e b
  rw [hgb'] at hle
  have hreal : Real.exp (2 * t) ≤ ((gd u : ℚ) : ℝ) := by
    have h5 : ((gd b : ℚ) : ℝ) ≤ ((gd u : ℚ) : ℝ) := Rat.cast_le.mpr hle
    calc Real.exp (2 * t) = ((gramDet b : ℚ) : ℝ) := hbdet.symm
      _ = ((gd b : ℚ) : ℝ) := rfl
      _ ≤ ((gd u : ℚ) : ℝ) := h5
  have hdimk : (dim X : ℝ) = k := by exact_mod_cast hdim
  calc Real.exp (2 * k * a) ≤ Real.exp (2 * t) := by
        apply Real.exp_le_exp.mpr
        rw [hdimk] at hta
        linarith
    _ ≤ ((gd u : ℚ) : ℝ) := hreal

/-- Scaled version: if the vectors `u j` are the images `castE R (g j)` of vectors of `G`, and their
real Gram determinant is positive, then it is at least `1` when `Lower G B (-log R)`. -/
theorem gram_lower_of_mem {G : Set (Vec m)} {B : Sub m} {R : ℝ} (hR : 0 < R)
    (hL : Lower G B (-Real.log R)) {r : ℕ} (u : Fin r → Euc m)
    (hu : ∀ j, ∃ g ∈ G, u j = castE R g) (hpos : 0 < (Matrix.gram ℝ u).det) :
    1 ≤ (Matrix.gram ℝ u).det := by
  choose g hgG hgu using hu
  have hfam : u = fun j => castE R (g j) := funext hgu
  subst hfam
  have hne := gd_ne_zero_of_gram_pos g hpos
  have hind := linIndep_of_gd_ne_zero hne
  have h1 := shared_gram hL g hind hgG
  rw [gram_castE_det, sq_pow_eq hR r]
  calc (1 : ℝ) = Real.exp (2 * r * Real.log R) * Real.exp (2 * r * (-Real.log R)) := by
        rw [← Real.exp_add]
        have h0 : 2 * (r : ℝ) * Real.log R + 2 * r * (-Real.log R) = 0 := by ring
        rw [h0, Real.exp_zero]
    _ ≤ Real.exp (2 * r * Real.log R) * ((gd g : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le

end LocalCount.Integration
