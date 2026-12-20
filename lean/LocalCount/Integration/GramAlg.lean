import Mathlib
import LocalCount.L4Plus.ProjOrth

/-!
# Track A, part 1: Gram determinants of finite families of rational vectors

For a finite family `v : ι → ℚ^m` let `Gm v` be its Gram matrix and `gd v` its determinant.
We prove, for the standard dot product:

* `gd_transform`: a square change of generators multiplies `gd` by the squared determinant;
* `gd_sum_elim`: `gd (a ⊕ b) = gd a * gd (q_a b)`, where `q_a` is the projection off `span a`;
* `gd_nonneg`, `gd_pos`: `gd ≥ 0`, and `gd > 0` for independent families;
* `gd_sum_le` (Fischer's inequality): `gd (a ⊕ b) ≤ gd a * gd b`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- Gram matrix of a finite family of rational vectors. -/
def Gm {ι : Type*} (v : ι → Vec m) : Matrix ι ι ℚ := Matrix.of fun i j => dot (v i) (v j)

/-- Gram determinant. -/
def gd {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Vec m) : ℚ := (Gm v).det

/-- Squared norm of the component of `x` orthogonal to `U`. -/
def cqd (U : Sub m) (x : Vec m) : ℚ := dot (coprojU U x) (coprojU U x)

theorem cqd_nonneg (U : Sub m) (x : Vec m) : 0 ≤ cqd U x := dot_self_nonneg _

theorem gd_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ ι) (v : ι → Vec m) : gd (fun k => v (e k)) = gd v :=
  Matrix.det_submatrix_equiv_self e (Gm v)

theorem mem_span_range_fun {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
    {v : ι → M} {x : M} (h : x ∈ Submodule.span R (Set.range v)) :
    ∃ c : ι → R, ∑ i, c i • v i = x := by
  first
    | exact (Submodule.mem_span_range_iff_exists_fun R).1 h
    | exact Submodule.mem_span_range_iff_exists_fun.1 h

theorem dot_zero_left' (y : Vec m) : dot 0 y = 0 := by simp [dot]

theorem dot_sum_left {ι : Type*} (s : Finset ι) (α : ι → ℚ) (v : ι → Vec m) (y : Vec m) :
    dot (∑ i ∈ s, α i • v i) y = ∑ i ∈ s, α i * dot (v i) y := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [dot]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add_left, ih, dot_smul_left]

theorem dot_sum_right {ι : Type*} (s : Finset ι) (α : ι → ℚ) (v : ι → Vec m) (y : Vec m) :
    dot y (∑ i ∈ s, α i • v i) = ∑ i ∈ s, α i * dot y (v i) := by
  rw [dot_comm, dot_sum_left]
  exact Finset.sum_congr rfl fun i _ => by rw [dot_comm]

theorem Gm_transform {ι κ : Type*} [Fintype ι] [Fintype κ] (v : ι → Vec m) (w : κ → Vec m)
    (M : Matrix κ ι ℚ) (hw : ∀ k, w k = ∑ i, M k i • v i) :
    Gm w = M * Gm v * M.transpose := by
  ext k l
  have h1 : Gm w k l = dot (w k) (w l) := rfl
  have h2 : (M * Gm v * M.transpose) k l = ∑ j, (∑ i, M k i * dot (v i) (v j)) * M l j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Gm, Matrix.of_apply]
  rw [h1, h2]
  calc dot (w k) (w l) = ∑ i, ∑ j, M k i * M l j * dot (v i) (v j) := by
        rw [hw k, hw l, dot_sum_left]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dot_sum_right, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ j, ∑ i, M k i * M l j * dot (v i) (v j) := Finset.sum_comm
    _ = ∑ j, (∑ i, M k i * dot (v i) (v j)) * M l j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring

theorem gd_transform {ι : Type*} [Fintype ι] [DecidableEq ι] (v w : ι → Vec m)
    (M : Matrix ι ι ℚ) (hw : ∀ k, w k = ∑ i, M k i • v i) :
    gd w = M.det ^ 2 * gd v := by
  unfold gd
  rw [Gm_transform v w M hw, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem projU_span_rep {ι : Type*} [Fintype ι] (a : ι → Vec m) (x : Vec m) :
    ∃ c : ι → ℚ, ∑ i, c i • a i = projU (Submodule.span ℚ (Set.range a)) x :=
  mem_span_range_fun (projU_mem (Submodule.span ℚ (Set.range a)) x)

/-- The Schur-complement formula: `gd (a ⊕ b) = gd a * gd (q_a b)`. -/
theorem gd_sum_elim {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι → Vec m) (b : κ → Vec m) :
    gd (Sum.elim a b) =
      gd a * gd (fun k => coprojU (Submodule.span ℚ (Set.range a)) (b k)) := by
  obtain ⟨S, hS⟩ : ∃ S : Sub m, S = Submodule.span ℚ (Set.range a) := ⟨_, rfl⟩
  rw [← hS]
  have ha : ∀ i, a i ∈ S := fun i => by
    rw [hS]
    exact Submodule.subset_span ⟨i, rfl⟩
  have hp : ∀ k, ∃ c : ι → ℚ, ∑ i, c i • a i = projU S (b k) := fun k => by
    rw [hS]
    exact projU_span_rep a (b k)
  choose C hC using hp
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℚ,
      M = Matrix.fromBlocks 1 0 (-(Matrix.of fun k i => C k i)) 1 := ⟨_, rfl⟩
  have hM : ∀ x, Sum.elim a (fun k => coprojU S (b k)) x = ∑ y, M x y • Sum.elim a b y := by
    intro x
    rw [hMdef]
    rcases x with i | k
    · rw [Fintype.sum_sum_type]
      simp [Matrix.one_apply]
    · have e1 : ∑ i, (-(Matrix.of fun k i => C k i) : Matrix κ ι ℚ) k i • a i
          = - projU S (b k) := by
        rw [← hC k, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [neg_smul]
      have e2 : ∑ k', (1 : Matrix κ κ ℚ) k k' • b k' = b k := by
        simp [Matrix.one_apply]
      rw [Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Sum.elim_inl,
        Sum.elim_inr]
      rw [e1, e2, coprojU_apply]
      abel
  have h0 : ∀ i l, dot (a i) (coprojU S (b l)) = 0 := fun i l =>
    mem_orth.1 (coprojU_mem_orth S (b l)) (a i) (ha i)
  have hG : Gm (Sum.elim a (fun k => coprojU S (b k))) =
      Matrix.fromBlocks (Gm a) 0 0 (Gm (fun k => coprojU S (b k))) := by
    ext x y
    rcases x with i | k <;> rcases y with j | l
    · simp [Gm]
    · simp [Gm, h0]
    · simp only [Gm, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      rw [dot_comm]
      exact h0 j k
    · simp [Gm]
  have h1 : gd (Sum.elim a (fun k => coprojU S (b k))) = M.det ^ 2 * gd (Sum.elim a b) :=
    gd_transform _ _ M hM
  have hMdet : M.det = 1 := by
    rw [hMdef, Matrix.det_fromBlocks_zero₁₂]
    simp
  have h2 : gd (Sum.elim a (fun k => coprojU S (b k))) =
      gd a * gd (fun k => coprojU S (b k)) := by
    unfold gd
    rw [hG, Matrix.det_fromBlocks_zero₂₁]
  rw [← h2, h1, hMdet]
  ring

theorem comp_finSumFin {α : Type*} {n : ℕ} (b : Fin (n + 1) → α) :
    (fun k => b (finSumFinEquiv (m := n) (n := 1) k)) =
      Sum.elim (fun i : Fin n => b (Fin.castAdd 1 i)) (fun k : Fin 1 => b (Fin.natAdd n k)) := by
  funext k
  rcases k with i | k
  · simp [finSumFinEquiv_apply_left]
  · simp [finSumFinEquiv_apply_right]

theorem gd_snoc {n : ℕ} (b : Fin (n + 1) → Vec m) :
    gd b = gd (fun i : Fin n => b (Fin.castAdd 1 i)) *
      cqd (Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)))
        (b (Fin.natAdd n 0)) := by
  have h1 : gd b = gd (Sum.elim (fun i : Fin n => b (Fin.castAdd 1 i))
      (fun k : Fin 1 => b (Fin.natAdd n k))) := by
    rw [← comp_finSumFin b]
    exact (gd_equiv (finSumFinEquiv (m := n) (n := 1)) b).symm
  rw [h1, gd_sum_elim]
  congr 1
  unfold gd
  rw [Matrix.det_fin_one]
  rfl

/-- Projecting off a bigger subspace shortens vectors. -/
theorem dot_coproj_le_of_mem (W : Sub m) (y w : Vec m) (hw : w ∈ W) :
    dot (coprojU W y) (coprojU W y) ≤ dot (y - w) (y - w) := by
  have h1 : coprojU W (y - w) = coprojU W y := by
    rw [map_sub, coprojU_eq_zero_iff.2 hw, sub_zero]
  have := dot_coprojU_le W (y - w)
  rwa [h1] at this

theorem cqd_coproj_le {ι : Type*} [Fintype ι] (U : Sub m) (a : ι → Vec m) (x : Vec m) :
    cqd (Submodule.span ℚ (Set.range fun i => coprojU U (a i))) (coprojU U x) ≤
      cqd (Submodule.span ℚ (Set.range a)) x := by
  obtain ⟨c, hc⟩ := projU_span_rep a x
  have hw : coprojU U (projU (Submodule.span ℚ (Set.range a)) x) ∈
      Submodule.span ℚ (Set.range fun i => coprojU U (a i)) := by
    rw [← hc, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := dot_coproj_le_of_mem _ (coprojU U x) _ hw
  have h2 : coprojU U x - coprojU U (projU (Submodule.span ℚ (Set.range a)) x) =
      coprojU U (x - projU (Submodule.span ℚ (Set.range a)) x) := by
    rw [map_sub]
  rw [h2] at h1
  have h3 := dot_coprojU_le U (x - projU (Submodule.span ℚ (Set.range a)) x)
  have h4 : coprojU (Submodule.span ℚ (Set.range a)) x =
      x - projU (Submodule.span ℚ (Set.range a)) x := coprojU_apply _ x
  unfold cqd
  rw [h4]
  exact h1.trans h3

theorem gd_nonneg_and_coproj_le (U : Sub m) (n : ℕ) :
    ∀ b : Fin n → Vec m, 0 ≤ gd b ∧ gd (fun i => coprojU U (b i)) ≤ gd b := by
  induction n with
  | zero =>
    intro b
    simp [gd, Gm]
  | succ n ih =>
    intro b
    have hs := gd_snoc b
    have hs' : gd (fun i => coprojU U (b i)) =
        gd (fun i : Fin n => coprojU U (b (Fin.castAdd 1 i))) *
          cqd (Submodule.span ℚ (Set.range fun i : Fin n => coprojU U (b (Fin.castAdd 1 i))))
            (coprojU U (b (Fin.natAdd n 0))) :=
      gd_snoc (fun i => coprojU U (b i))
    obtain ⟨h0a, hla⟩ := ih (fun i : Fin n => b (Fin.castAdd 1 i))
    obtain ⟨h0a', _⟩ := ih (fun i : Fin n => coprojU U (b (Fin.castAdd 1 i)))
    have hd := cqd_coproj_le U (fun i : Fin n => b (Fin.castAdd 1 i)) (b (Fin.natAdd n 0))
    have hd0 := cqd_nonneg (Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)))
      (b (Fin.natAdd n 0))
    refine ⟨?_, ?_⟩
    · rw [hs]
      exact mul_nonneg h0a hd0
    · rw [hs', hs]
      calc _ ≤ gd (fun i : Fin n => coprojU U (b (Fin.castAdd 1 i))) *
            cqd (Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)))
              (b (Fin.natAdd n 0)) := mul_le_mul_of_nonneg_left hd h0a'
        _ ≤ _ := mul_le_mul_of_nonneg_right hla hd0

theorem gd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → Vec m) : 0 ≤ gd v := by
  rw [← gd_equiv (Fintype.equivFin ι).symm v]
  exact (gd_nonneg_and_coproj_le ⊥ _ (fun k => v ((Fintype.equivFin ι).symm k))).1

theorem gd_coproj_le {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Sub m) (b : ι → Vec m) :
    gd (fun k => coprojU U (b k)) ≤ gd b := by
  rw [← gd_equiv (Fintype.equivFin ι).symm b,
    ← gd_equiv (Fintype.equivFin ι).symm (fun k => coprojU U (b k))]
  exact (gd_nonneg_and_coproj_le U _ (fun k => b ((Fintype.equivFin ι).symm k))).2

/-- Fischer's inequality for Gram determinants. -/
theorem gd_sum_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : ι → Vec m) (b : κ → Vec m) : gd (Sum.elim a b) ≤ gd a * gd b := by
  rw [gd_sum_elim]
  exact mul_le_mul_of_nonneg_left (gd_coproj_le _ b) (gd_nonneg a)

theorem not_mem_span_snoc {n : ℕ} {b : Fin (n + 1) → Vec m} (hli : LinearIndependent ℚ b) :
    b (Fin.natAdd n 0) ∉ Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)) := by
  intro hx
  obtain ⟨c, hc⟩ := mem_span_range_fun hx
  have hli' : LinearIndependent ℚ (Sum.elim (fun i : Fin n => b (Fin.castAdd 1 i))
      (fun k : Fin 1 => b (Fin.natAdd n k))) := by
    rw [← comp_finSumFin b]
    exact hli.comp _ (finSumFinEquiv (m := n) (n := 1)).injective
  have h := Fintype.linearIndependent_iff.1 hli' (Sum.elim (fun i => - c i) (fun _ => 1)) (by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, hc]
    simp) (Sum.inr 0)
  simp at h

theorem gd_pos_fin : ∀ (n : ℕ) (b : Fin n → Vec m), LinearIndependent ℚ b → 0 < gd b
  | 0, b, _ => by simp [gd, Gm]
  | n + 1, b, hli => by
    rw [gd_snoc b]
    have hlia : LinearIndependent ℚ (fun i : Fin n => b (Fin.castAdd 1 i)) :=
      hli.comp _ (Fin.castAdd_injective n 1)
    have h1 := gd_pos_fin n _ hlia
    have h2 : 0 < cqd (Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)))
        (b (Fin.natAdd n 0)) := by
      rcases (cqd_nonneg (Submodule.span ℚ (Set.range fun i : Fin n => b (Fin.castAdd 1 i)))
        (b (Fin.natAdd n 0))).lt_or_eq with h | h
      · exact h
      · exfalso
        have h3 := dot_self_eq_zero h.symm
        exact not_mem_span_snoc hli (coprojU_eq_zero_iff.1 h3)
    exact mul_pos h1 h2

theorem gd_pos {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ι → Vec m}
    (h : LinearIndependent ℚ v) : 0 < gd v := by
  rw [← gd_equiv (Fintype.equivFin ι).symm v]
  exact gd_pos_fin _ _ (h.comp _ (Fintype.equivFin ι).symm.injective)

end LocalCount.Integration
