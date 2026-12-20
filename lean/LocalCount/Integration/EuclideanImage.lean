import Mathlib
import LocalCount.Integration.GramAlg

/-!
# Track B, part 1: the coordinate cast of rational vectors into Euclidean space

`castE s x` is the vector `(s * x_i)_i` of `EuclideanSpace ℝ (Fin m)`. We prove that it is additive,
injective for `s ≠ 0`, that its inner products are `s² · dot`, that the Gram determinant of a family is
`(s²)^k · gd`, that the image of a `ℤ`-span is the `ℤ`-span of the images, and that the `ℤ`-span of a
real-independent finite family is discrete.
-/

open LocalCount.Level LocalCount.L4Plus.Proj
open scoped InnerProductSpace

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- Euclidean space of dimension `m`. -/
abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The scaled coordinate cast of a rational vector. -/
def castE (s : ℝ) (x : Vec m) : Euc m := WithLp.toLp 2 (fun i => s * ((x i : ℚ) : ℝ))

theorem castE_add (s : ℝ) (x y : Vec m) : castE s (x + y) = castE s x + castE s y := by
  unfold castE
  rw [← WithLp.toLp_add]
  congr 1
  funext i
  simp [mul_add]

/-- The cast as an additive homomorphism. -/
def castHom (s : ℝ) : Vec m →+ Euc m := AddMonoidHom.mk' (castE s) (castE_add s)

theorem castE_sum {ι : Type*} (s : ℝ) (t : Finset ι) (f : ι → Vec m) :
    castE s (∑ i ∈ t, f i) = ∑ i ∈ t, castE s (f i) := by
  first
    | exact map_sum (castHom s) f t
    | simpa [castHom] using map_sum (castHom s) f t

theorem castE_zsmul (s : ℝ) (n : ℤ) (x : Vec m) : castE s (n • x) = n • castE s x := by
  first
    | exact map_zsmul (castHom s) n x
    | simpa [castHom] using map_zsmul (castHom s) n x

theorem castE_injective {s : ℝ} (hs : s ≠ 0) : Function.Injective (castE (m := m) s) := by
  intro x y h
  funext i
  have h1 := congrFun (congrArg WithLp.ofLp h) i
  simp only [castE, WithLp.ofLp_toLp] at h1
  have h2 : ((x i : ℚ) : ℝ) = ((y i : ℚ) : ℝ) := mul_left_cancel₀ hs h1
  exact_mod_cast h2

theorem inner_castE (s : ℝ) (x y : Vec m) :
    ⟪castE s x, castE s y⟫_ℝ = s ^ 2 * ((dot x y : ℚ) : ℝ) := by
  unfold castE
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, dot, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_castE_sq (s : ℝ) (x : Vec m) :
    ‖castE s x‖ ^ 2 = s ^ 2 * ((dot x x : ℚ) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, inner_castE]

theorem gram_castE_det (s : ℝ) {k : ℕ} (g : Fin k → Vec m) :
    (Matrix.gram ℝ (fun i => castE s (g i))).det = (s ^ 2) ^ k * ((gd g : ℚ) : ℝ) := by
  have h : Matrix.gram ℝ (fun i => castE s (g i)) =
      (s ^ 2) • (Rat.castHom ℝ).mapMatrix (Gm g) := by
    ext i j
    rw [Matrix.gram_apply, inner_castE]
    simp [Gm]
  have hdet : ((Rat.castHom ℝ).mapMatrix (Gm g)).det = ((gd g : ℚ) : ℝ) := by
    rw [← RingHom.map_det]
    first
      | rfl
      | simp [gd]
  rw [h, Matrix.det_smul, hdet, Fintype.card_fin]

theorem gd_ne_zero_of_gram_pos {s : ℝ} {k : ℕ} (g : Fin k → Vec m)
    (h : 0 < (Matrix.gram ℝ (fun i => castE s (g i))).det) : gd g ≠ 0 := by
  intro h0
  rw [gram_castE_det, h0] at h
  simp at h

theorem linIndep_real {s : ℝ} (hs : s ≠ 0) {k : ℕ} {g : Fin k → Vec m}
    (hg : LinearIndependent ℚ g) : LinearIndependent ℝ (fun i => castE s (g i)) := by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  rw [gram_castE_det]
  have h1 : (0 : ℝ) < (s ^ 2) ^ k := by positivity
  have h2 : (0 : ℝ) < ((gd g : ℚ) : ℝ) := by exact_mod_cast gd_pos hg
  exact (mul_pos h1 h2).ne'

/-! ### Spans -/

theorem castE_mem_span {s : ℝ} {n : ℕ} (c : Fin n → Vec m) {z : Vec m}
    (hz : z ∈ Submodule.span ℤ (Set.range c)) :
    castE s z ∈ Submodule.span ℤ (Set.range fun j => castE s (c j)) := by
  obtain ⟨a, ha⟩ := mem_span_range_fun hz
  rw [← ha, castE_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [castE_zsmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem exists_of_mem_castSpan {s : ℝ} {n : ℕ} (c : Fin n → Vec m) {x : Euc m}
    (hx : x ∈ Submodule.span ℤ (Set.range fun j => castE s (c j))) :
    ∃ z ∈ Submodule.span ℤ (Set.range c), x = castE s z := by
  obtain ⟨a, ha⟩ := mem_span_range_fun hx
  refine ⟨∑ j, a j • c j,
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  rw [castE_sum, ← ha]
  exact Finset.sum_congr rfl fun j _ => (castE_zsmul s (a j) (c j)).symm

theorem finrank_span_zint {k : ℕ} {w : Fin k → Euc m} (hw : LinearIndependent ℝ w) :
    Module.finrank ℤ (Submodule.span ℤ (Set.range w)) = k := by
  have h := LinearIndependent.restrict_scalars' ℤ hw
  have h2 := Module.finrank_eq_card_basis (Module.Basis.span h)
  simpa using h2

theorem discrete_span_of_linIndep {k : ℕ} {w : Fin k → Euc m} (hw : LinearIndependent ℝ w) :
    DiscreteTopology (Submodule.span ℤ (Set.range w)) := by
  classical
  obtain ⟨V, bV, hbV⟩ : ∃ (V : Submodule ℝ (Euc m)) (bV : Module.Basis (Fin k) ℝ V),
      ∀ j, (bV j : Euc m) = w j :=
    ⟨_, Module.Basis.span hw, fun j => by simp [Module.Basis.span_apply]⟩
  have hle : Submodule.span ℤ (Set.range w) ≤
      Submodule.map (V.subtype.restrictScalars ℤ) (Submodule.span ℤ (Set.range bV)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_map.mpr ⟨bV j, Submodule.subset_span ⟨j, rfl⟩, hbV j⟩
  have hV : ∀ x : Submodule.span ℤ (Set.range w), (x : Euc m) ∈ V := by
    intro x
    obtain ⟨y, _, hy⟩ := Submodule.mem_map.mp (hle x.2)
    have h1 : (x : Euc m) = (y : Euc m) := hy.symm
    rw [h1]
    exact y.2
  have hL : ∀ x : Submodule.span ℤ (Set.range w),
      (⟨(x : Euc m), hV x⟩ : V) ∈ Submodule.span ℤ (Set.range bV) := by
    intro x
    obtain ⟨y, hyL, hy⟩ := Submodule.mem_map.mp (hle x.2)
    have h1 : (⟨(x : Euc m), hV x⟩ : V) = y := Subtype.ext hy.symm
    rw [h1]
    exact hyL
  have hc1 : Continuous (fun x : Submodule.span ℤ (Set.range w) => (⟨(x : Euc m), hV x⟩ : V)) :=
    Continuous.subtype_mk continuous_subtype_val hV
  have hc2 : Continuous (fun x : Submodule.span ℤ (Set.range w) =>
      (⟨(⟨(x : Euc m), hV x⟩ : V), hL x⟩ : Submodule.span ℤ (Set.range bV))) :=
    Continuous.subtype_mk hc1 hL
  have hinj : Function.Injective (fun x : Submodule.span ℤ (Set.range w) =>
      (⟨(⟨(x : Euc m), hV x⟩ : V), hL x⟩ : Submodule.span ℤ (Set.range bV))) := by
    intro x y h
    have h1 := congrArg (fun z : Submodule.span ℤ (Set.range bV) => ((z : V) : Euc m)) h
    exact Subtype.ext h1
  haveI : DiscreteTopology (Submodule.span ℤ (Set.range bV)) := inferInstance
  exact DiscreteTopology.of_continuous_injective hc2 hinj

/-! ### Real-number helpers -/

theorem le_mul_sqrt_of_sq_le {x a c : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : x ^ 2 ≤ a ^ 2 * c) :
    x ≤ a * Real.sqrt c := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (a ^ 2 * c) := Real.sqrt_le_sqrt h
    _ = a * Real.sqrt c := by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]

theorem sq_pow_eq {s : ℝ} (hs : 0 < s) (k : ℕ) : (s ^ 2) ^ k = Real.exp (2 * k * Real.log s) := by
  rw [← Real.exp_log (pow_pos (pow_pos hs 2) k), Real.log_pow, Real.log_pow]
  congr 1
  push_cast
  ring

theorem pow_two_mul_eq_exp {y : ℝ} (hy : 0 < y) (k : ℕ) :
    y ^ (2 * k) = Real.exp (2 * k * Real.log y) := by
  rw [← Real.exp_log (pow_pos hy (2 * k)), Real.log_pow]
  congr 1
  push_cast
  ring

theorem finset_card_le_ncard {α β : Type*} (P : Finset α) (f : α → β) (hf : Function.Injective f)
    (S : Set β) (hS : S.Finite) (hsub : ∀ z ∈ P, f z ∈ S) : P.card ≤ S.ncard := by
  classical
  have h1 : (P.image f).card = P.card := Finset.card_image_of_injective _ hf
  have h2 : ((P.image f : Finset β) : Set β) ⊆ S := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact hsub z hz
  rw [← h1, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard h2 hS

end LocalCount.Integration
