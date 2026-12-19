import LocalCount.Level.Defs

/-!
# L4+ package B: rational orthogonal projections

For a rational subspace `U ≤ ℚ^m`, the orthogonal complement `orth U` of `LocalCount.Level.Defs`
is the set of vectors orthogonal to `U` for the dot product. Because `∑ x_i² = 0` forces `x = 0`
over `ℚ`, the dot product restricted to `U` is nondegenerate, and every vector splits uniquely as
`p_U x + q_U x` with `p_U x ∈ U` and `q_U x ∈ orth U`. Both projections are linear and contract
the squared norm (Pythagoras).
-/

open Finset

noncomputable section

namespace LocalCount.L4Plus.Proj

open LocalCount.Level

variable {m : ℕ}

/-- The standard dot product on `ℚ^m`. -/
def dot (u v : Vec m) : ℚ := ∑ i, u i * v i

theorem dot_comm (u v : Vec m) : dot u v = dot v u := by
  unfold dot
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem dot_add_right (u v w : Vec m) : dot u (v + w) = dot u v + dot u w := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]
  ring

theorem dot_add_left (u v w : Vec m) : dot (u + v) w = dot u w + dot v w := by
  rw [dot_comm (u + v) w, dot_add_right, dot_comm w u, dot_comm w v]

theorem dot_sub_right (u v w : Vec m) : dot u (v - w) = dot u v - dot u w := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  ring

theorem dot_smul_right (c : ℚ) (u v : Vec m) : dot u (c • v) = c * dot u v := by
  unfold dot
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem dot_smul_left (c : ℚ) (u v : Vec m) : dot (c • u) v = c * dot u v := by
  rw [dot_comm, dot_smul_right, dot_comm]

theorem dot_self_nonneg (u : Vec m) : 0 ≤ dot u u :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

theorem dot_self_eq_zero {u : Vec m} (h : dot u u = 0) : u = 0 := by
  unfold dot at h
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).1 h
  funext i
  exact mul_self_eq_zero.1 (h2 i (Finset.mem_univ i))

theorem dotLin_apply (u v : Vec m) : dotLin u v = dot u v := by
  unfold dotLin dot
  simp [LinearMap.sum_apply]

/-- `orth` is exactly dot-product orthogonality. -/
theorem mem_orth {U : Sub m} {x : Vec m} : x ∈ orth U ↔ ∀ u ∈ U, dot u x = 0 := by
  unfold orth
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, dotLin_apply]

theorem eq_zero_of_mem_of_mem_orth {U : Sub m} {u : Vec m} (h1 : u ∈ U) (h2 : u ∈ orth U) :
    u = 0 :=
  dot_self_eq_zero ((mem_orth.1 h2) u h1)

/-- The dot product as a bilinear map. -/
def dotBil : Vec m →ₗ[ℚ] Vec m →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ dot dot_add_left
    (fun c u v => by rw [dot_smul_left, smul_eq_mul])
    dot_add_right
    (fun c u v => by rw [dot_smul_right, smul_eq_mul])

/-- `x ↦ (a ↦ ⟨x, a⟩)` into the dual of `U`. -/
def restr (U : Sub m) : Vec m →ₗ[ℚ] Module.Dual ℚ U :=
  U.dualRestrict ∘ₗ (dotBil (m := m))

/-- The dot pairing of `U` with itself, as a map into its dual. -/
def gram (U : Sub m) : U →ₗ[ℚ] Module.Dual ℚ U := restr U ∘ₗ U.subtype

theorem restr_apply (U : Sub m) (x : Vec m) (a : U) : restr U x a = dot x (a : Vec m) := rfl

theorem gram_apply (U : Sub m) (a b : U) : gram U a b = dot (a : Vec m) (b : Vec m) := rfl

theorem gram_injective (U : Sub m) : Function.Injective (gram U) := by
  refine (injective_iff_map_eq_zero (gram U)).2 fun a ha => ?_
  have h1 : gram U a a = 0 := by simp [ha]
  rw [gram_apply] at h1
  exact Subtype.ext (dot_self_eq_zero h1)

theorem gram_bijective (U : Sub m) : Function.Bijective (gram U) := by
  refine ⟨gram_injective U, ?_⟩
  have hdim : Module.finrank ℚ U = Module.finrank ℚ (Module.Dual ℚ U) := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 (gram_injective U)

/-- `gram U` as a linear equivalence. -/
def gramEquiv (U : Sub m) : U ≃ₗ[ℚ] Module.Dual ℚ U :=
  LinearEquiv.ofBijective (gram U) (gram_bijective U)

/-- The orthogonal projection `p_U` onto `U`. -/
def projU (U : Sub m) : Vec m →ₗ[ℚ] Vec m :=
  U.subtype ∘ₗ ((gramEquiv U).symm : Module.Dual ℚ U →ₗ[ℚ] U) ∘ₗ restr U

theorem projU_apply (U : Sub m) (x : Vec m) :
    projU U x = ((gramEquiv U).symm (restr U x) : Vec m) := rfl

theorem projU_mem (U : Sub m) (x : Vec m) : projU U x ∈ U := by
  rw [projU_apply]
  exact ((gramEquiv U).symm (restr U x)).2

theorem projU_dot (U : Sub m) (x a : Vec m) (ha : a ∈ U) : dot (projU U x) a = dot x a := by
  have h : gramEquiv U ((gramEquiv U).symm (restr U x)) = restr U x :=
    LinearEquiv.apply_symm_apply _ _
  have h2 := congrArg (fun f => f ⟨a, ha⟩) h
  exact h2

/-- The complementary projection `q_U = 1 - p_U`, onto `orth U`. -/
def coprojU (U : Sub m) : Vec m →ₗ[ℚ] Vec m := LinearMap.id - projU U

theorem coprojU_apply (U : Sub m) (x : Vec m) : coprojU U x = x - projU U x := by
  simp [coprojU]

theorem coprojU_mem_orth (U : Sub m) (x : Vec m) : coprojU U x ∈ orth U := by
  rw [mem_orth]
  intro u hu
  rw [coprojU_apply, dot_sub_right, dot_comm u (projU U x), projU_dot U x u hu, dot_comm]
  ring

/-- Uniqueness of the orthogonal decomposition. -/
theorem proj_unique {U : Sub m} {x a b : Vec m} (ha : a ∈ U) (hb : b ∈ orth U)
    (hab : a + b = x) : a = projU U x ∧ b = coprojU U x := by
  subst hab
  have hq : coprojU U (a + b) ∈ orth U := coprojU_mem_orth U (a + b)
  have hd1 : a - projU U (a + b) ∈ U := U.sub_mem ha (projU_mem U (a + b))
  have hd2 : a - projU U (a + b) ∈ orth U := by
    have e : a - projU U (a + b) = coprojU U (a + b) - b := by
      rw [coprojU_apply]
      abel
    rw [e]
    exact (orth U).sub_mem hq hb
  have h0 := eq_zero_of_mem_of_mem_orth hd1 hd2
  have ha' : a = projU U (a + b) := sub_eq_zero.1 h0
  refine ⟨ha', ?_⟩
  rw [coprojU_apply, ← ha']
  abel

theorem projU_of_mem {U : Sub m} {x : Vec m} (hx : x ∈ U) : projU U x = x :=
  ((proj_unique hx (zero_mem _) (add_zero x)).1).symm

theorem projU_eq_zero_iff {U : Sub m} {x : Vec m} : projU U x = 0 ↔ x ∈ orth U := by
  constructor
  · intro h
    have h1 := coprojU_mem_orth U x
    rwa [coprojU_apply, h, sub_zero] at h1
  · intro h
    exact ((proj_unique (zero_mem U) h (zero_add x)).1).symm

theorem coprojU_eq_zero_iff {U : Sub m} {x : Vec m} : coprojU U x = 0 ↔ x ∈ U := by
  constructor
  · intro h
    rw [coprojU_apply, sub_eq_zero] at h
    have h1 := projU_mem U x
    rwa [← h] at h1
  · intro h
    rw [coprojU_apply, projU_of_mem h, sub_self]

theorem ker_projU (U : Sub m) : LinearMap.ker (projU U) = orth U := by
  ext x
  rw [LinearMap.mem_ker, projU_eq_zero_iff]

theorem ker_coprojU (U : Sub m) : LinearMap.ker (coprojU U) = U := by
  ext x
  rw [LinearMap.mem_ker, coprojU_eq_zero_iff]

/-- Pythagoras: `|x|² = |p_U x|² + |q_U x|²`. -/
theorem dot_self_split (U : Sub m) (x : Vec m) :
    dot x x = dot (projU U x) (projU U x) + dot (coprojU U x) (coprojU U x) := by
  have hc : dot (projU U x) (coprojU U x) = 0 :=
    mem_orth.1 (coprojU_mem_orth U x) _ (projU_mem U x)
  have hx : projU U x + coprojU U x = x := by
    rw [coprojU_apply]
    abel
  calc dot x x = dot (projU U x + coprojU U x) (projU U x + coprojU U x) := by rw [hx]
    _ = dot (projU U x) (projU U x) + dot (coprojU U x) (coprojU U x) := by
      rw [dot_add_left, dot_add_right, dot_add_right, dot_comm (coprojU U x) (projU U x), hc]
      ring

theorem dot_projU_le (U : Sub m) (x : Vec m) : dot (projU U x) (projU U x) ≤ dot x x := by
  have h1 := dot_self_split U x
  have h2 := dot_self_nonneg (coprojU U x)
  linarith

theorem dot_coprojU_le (U : Sub m) (x : Vec m) : dot (coprojU U x) (coprojU U x) ≤ dot x x := by
  have h1 := dot_self_split U x
  have h2 := dot_self_nonneg (projU U x)
  linarith

/-- The integer squared norm is the dot product of the rational image. -/
theorem normSq_eq_dot (y : IVec m) : (normSq y : ℚ) = dot (toVec y) (toVec y) := by
  simp [normSq, dot, toVec, sq]

/-- For `T ≤ V`, `V = T ⊔ (V ⊓ T^⊥)`. -/
theorem sup_inf_orth {T V : Sub m} (h : T ≤ V) : T ⊔ (V ⊓ orth T) = V := by
  apply le_antisymm
  · exact sup_le h inf_le_left
  · intro x hx
    have h1 : projU T x ∈ T := projU_mem T x
    have h2 : coprojU T x ∈ V ⊓ orth T :=
      Submodule.mem_inf.2 ⟨by rw [coprojU_apply]; exact V.sub_mem hx (h h1),
        coprojU_mem_orth T x⟩
    have e : projU T x + coprojU T x = x := by
      rw [coprojU_apply]
      abel
    rw [← e]
    exact Submodule.add_mem_sup h1 h2

theorem inf_inf_orth_eq_bot (T V : Sub m) : T ⊓ (V ⊓ orth T) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  obtain ⟨_, h3⟩ := Submodule.mem_inf.1 h2
  exact (Submodule.mem_bot ℚ).2 (eq_zero_of_mem_of_mem_orth h1 h3)

/-- `V = T ⊕ (V ∩ T^⊥)` at the level of dimensions, for `T ≤ V`. -/
theorem dim_split {T V : Sub m} (h : T ≤ V) : dim V = dim T + dim (V ⊓ orth T) := by
  have key := Submodule.finrank_sup_add_finrank_inf_eq T (V ⊓ orth T)
  have h0 : Module.finrank ℚ (⊥ : Sub m) = 0 := by simp
  rw [sup_inf_orth h, inf_inf_orth_eq_bot, h0] at key
  unfold dim
  omega

/-- For `X ≤ V`, `V ∩ (V ∩ X^⊥)^⊥ = X`. -/
theorem inf_orth_inf_orth {V X : Sub m} (h : X ≤ V) : V ⊓ orth (V ⊓ orth X) = X := by
  apply le_antisymm
  · intro v hv
    obtain ⟨hvV, hvo⟩ := Submodule.mem_inf.1 hv
    have hp : projU X v ∈ X := projU_mem X v
    have hqo : coprojU X v ∈ orth X := coprojU_mem_orth X v
    have hq : coprojU X v ∈ V ⊓ orth X :=
      Submodule.mem_inf.2 ⟨by rw [coprojU_apply]; exact V.sub_mem hvV (h hp), hqo⟩
    have hvpq : projU X v + coprojU X v = v := by
      rw [coprojU_apply]
      abel
    have e : dot (coprojU X v) v
        = dot (coprojU X v) (projU X v) + dot (coprojU X v) (coprojU X v) := by
      rw [← dot_add_right, hvpq]
    have h1 : dot (coprojU X v) v = 0 := mem_orth.1 hvo _ hq
    have h2' : dot (coprojU X v) (projU X v) = 0 := by
      rw [dot_comm]
      exact mem_orth.1 hqo _ hp
    have h3 : dot (coprojU X v) (coprojU X v) = 0 := by linarith
    have h4 : coprojU X v = 0 := dot_self_eq_zero h3
    exact coprojU_eq_zero_iff.1 h4
  · intro x hx
    refine Submodule.mem_inf.2 ⟨h hx, ?_⟩
    rw [mem_orth]
    intro u hu
    obtain ⟨_, hu2⟩ := Submodule.mem_inf.1 hu
    rw [dot_comm]
    exact mem_orth.1 hu2 x hx

end LocalCount.L4Plus.Proj

#print axioms LocalCount.L4Plus.Proj.inf_orth_inf_orth
#print axioms LocalCount.L4Plus.Proj.dim_split
#print axioms LocalCount.L4Plus.Proj.proj_unique
