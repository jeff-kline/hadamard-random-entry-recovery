import LocalCount.Level.TypeDist
import LocalCount.Level.StatementsCompat
import LocalCount.Level.EntropyProduct
import LocalCount.Level.ExperimentGreedy

/-!
# The experiment of Lemma 3.2: setup (plan item E2)

Given a distribution `ν` on types (`TypeDist Zs k u`), the one-draw space is
`Ω0 ν = {(τ, ρ) : τ ∈ ν.supp, ρ ∈ τ.reps}` with weight `ν(τ) / |τ.reps|`; `Y0 (τ, ρ) = ρ.val` is
the value, uniform on the type given `τ` (the values of a type are distinct, so `ρ` and `Y` carry the
same information). The experiment space is `Fin c → Ω0 ν` with the product law
`(P0 ν).pi c`.

Definitions: `pj` (the marginal `ℙ(Y(j) ≠ 0)`), `Dset ν θ = {j : p_j > θ}`, `Jset` (`J_i`), `Kset`.
Facts: `sum_pj_le`, `card_Dset_le`, `card_Jset_permitted`, `Jset_update` (`J_i` depends only on `ω_{-i}`),
`Jset_subset_Kset`, `card_Kset_sdiff_le`, `expect_bad_le`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ}

/-- One draw: a type `τ` in the support of `ν` and a representation in `τ`. -/
abbrev Ω0 (ν : TypeDist Zs k u) : Type := Σ τ : ↥ν.supp, ↥(τ.1.reps)

/-- The type of a draw. -/
def T0 {ν : TypeDist Zs k u} (ω : Ω0 ν) : TypeT Zs k u := ω.1.1

/-- The representation of a draw. -/
def R0 {ν : TypeDist Zs k u} (ω : Ω0 ν) : Rep m k := ω.2.1

/-- The value `Y` of a draw. -/
def Y0 {ν : TypeDist Zs k u} (ω : Ω0 ν) : IVec m := (R0 ω).val

lemma R0_mem {ν : TypeDist Zs k u} (ω : Ω0 ν) : R0 ω ∈ (T0 ω).reps := ω.2.2

lemma Y0_normSq_le {ν : TypeDist Zs k u} (ω : Ω0 ν) : normSq (Y0 ω) ≤ (k : ℤ) * u :=
  (mem_reps_prop ((T0 ω).sub (R0_mem ω))).1

/-- The one-draw law: weight `ν(τ) / |reps τ|`. -/
def P0 (ν : TypeDist Zs k u) : FinProb (Ω0 ν) where
  p ω := ν.wt ω.1.1 / (ω.1.1.reps.card : ℝ)
  nonneg ω := div_nonneg (ν.nonneg _) (Nat.cast_nonneg _)
  sum_one := by
    rw [Fintype.sum_sigma]
    have h : ∀ τ : ↥ν.supp, ∑ ρ : ↥(τ.1.reps), ν.wt τ.1 / (τ.1.reps.card : ℝ) = ν.wt τ.1 := by
      intro τ
      have hc : (τ.1.reps.card : ℝ) ≠ 0 := by exact_mod_cast τ.1.nonempty.card_pos.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      field_simp
    calc _ = ∑ τ : ↥ν.supp, ν.wt τ.1 := Finset.sum_congr rfl (fun τ _ => h τ)
      _ = ∑ τ ∈ ν.supp, ν.wt τ := Finset.sum_coe_sort ν.supp ν.wt
      _ = 1 := ν.sum_one

lemma P0_p (ν : TypeDist Zs k u) (ω : Ω0 ν) :
    (P0 ν).p ω = ν.wt ω.1.1 / (ω.1.1.reps.card : ℝ) := rfl

/-- The law of the type of a draw: `𝔼 f(T) = ∑_τ ν(τ) f(τ)`. -/
lemma expect_P0 (ν : TypeDist Zs k u) (f : TypeT Zs k u → ℝ) :
    (P0 ν).expect (fun ω => f (T0 ω)) = ∑ τ ∈ ν.supp, ν.wt τ * f τ := by
  unfold FinProb.expect
  rw [Fintype.sum_sigma]
  have h : ∀ τ : ↥ν.supp, ∑ ρ : ↥(τ.1.reps),
      ν.wt τ.1 / (τ.1.reps.card : ℝ) * f τ.1 = ν.wt τ.1 * f τ.1 := by
    intro τ
    have hc : (τ.1.reps.card : ℝ) ≠ 0 := by exact_mod_cast τ.1.nonempty.card_pos.ne'
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp
  calc _ = ∑ τ : ↥ν.supp, ν.wt τ.1 * f τ.1 := Finset.sum_congr rfl (fun τ _ => h τ)
    _ = ∑ τ ∈ ν.supp, ν.wt τ * f τ := Finset.sum_coe_sort ν.supp (fun τ => ν.wt τ * f τ)

/-! ## Support sizes -/

lemma card_supp_Y0_le {ν : TypeDist Zs k u} (ω : Ω0 ν) : ((suppV (Y0 ω)).card : ℝ) ≤ (k : ℝ) * u := by
  have h1 : ((suppV (Y0 ω)).card : ℤ) ≤ (k : ℤ) * u :=
    le_trans (card_supp_le_normSq _) (Y0_normSq_le ω)
  exact_mod_cast h1

lemma ind_sum_le {ν : TypeDist Zs k u} (ω : Ω0 ν) :
    (∑ j, if Y0 ω j ≠ 0 then (1 : ℝ) else 0) ≤ (k : ℝ) * u := by
  rw [Finset.sum_boole]
  exact card_supp_Y0_le ω

/-- `p_j = ℙ(Y(j) ≠ 0)`. -/
def pj (ν : TypeDist Zs k u) (j : Fin m) : ℝ :=
  (P0 ν).expect fun ω => if Y0 ω j ≠ 0 then 1 else 0

lemma pj_nonneg (ν : TypeDist Zs k u) (j : Fin m) : 0 ≤ pj ν j := by
  unfold pj FinProb.expect
  exact Finset.sum_nonneg fun ω _ =>
    mul_nonneg ((P0 ν).nonneg ω) (ite_nonneg zero_le_one le_rfl)

/-- `∑_j p_j ≤ w = k u`. -/
lemma sum_pj_le (ν : TypeDist Zs k u) : ∑ j, pj ν j ≤ (k : ℝ) * u := by
  unfold pj FinProb.expect
  rw [Finset.sum_comm]
  calc ∑ ω, ∑ j, (P0 ν).p ω * (if Y0 ω j ≠ 0 then (1 : ℝ) else 0)
      = ∑ ω, (P0 ν).p ω * ∑ j, (if Y0 ω j ≠ 0 then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun ω _ => by rw [Finset.mul_sum]
    _ ≤ ∑ ω, (P0 ν).p ω * ((k : ℝ) * u) :=
        Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ind_sum_le ω) ((P0 ν).nonneg ω)
    _ = (k : ℝ) * u := by rw [← Finset.sum_mul, (P0 ν).sum_one, one_mul]

/-! ## The sets `D`, `J_i`, `K` -/

/-- `D = {j : p_j > θ}`. -/
def Dset (ν : TypeDist Zs k u) (θ : ℝ) : Finset (Fin m) :=
  Finset.univ.filter fun j => θ < pj ν j

lemma card_Dset_mul_le (ν : TypeDist Zs k u) (θ : ℝ) :
    ((Dset ν θ).card : ℝ) * θ ≤ (k : ℝ) * u := by
  calc ((Dset ν θ).card : ℝ) * θ = ∑ j ∈ Dset ν θ, θ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Dset ν θ, pj ν j := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
    _ ≤ ∑ j, pj ν j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pj_nonneg ν j)
    _ ≤ (k : ℝ) * u := sum_pj_le ν

/-- `|D| ≤ c w e^{a/4}` for the threshold `θ = e^{-a/4} / c`. -/
lemma card_Dset_le (ν : TypeDist Zs k u) {c : ℕ} (hc : 0 < c) (a : ℝ) :
    ((Dset ν (Real.exp (-(a / 4)) / c)).card : ℝ) ≤ c * ((k : ℝ) * u) * Real.exp (a / 4) := by
  have h := card_Dset_mul_le ν (Real.exp (-(a / 4)) / c)
  have hE : 0 < Real.exp (a / 4) := Real.exp_pos _
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Real.exp_neg] at h
  have hE' := hE.ne'
  have hc'' := hc'.ne'
  have e : ((Dset ν ((Real.exp (a / 4))⁻¹ / c)).card : ℝ) =
      ((Dset ν ((Real.exp (a / 4))⁻¹ / c)).card : ℝ) * ((Real.exp (a / 4))⁻¹ / c) *
        (c * Real.exp (a / 4)) := by
    field_simp
  rw [Real.exp_neg]
  calc ((Dset ν ((Real.exp (a / 4))⁻¹ / c)).card : ℝ)
      = ((Dset ν ((Real.exp (a / 4))⁻¹ / c)).card : ℝ) * ((Real.exp (a / 4))⁻¹ / c) *
        (c * Real.exp (a / 4)) := e
    _ ≤ ((k : ℝ) * u) * (c * Real.exp (a / 4)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = c * ((k : ℝ) * u) * Real.exp (a / 4) := by ring

/-- `J_i = D ∪ ⋃_{h ≠ i} suppV Y_h`. -/
def Jset (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c) (ω : Fin c → Ω0 ν) :
    Finset (Fin m) :=
  D ∪ (Finset.univ.erase i).biUnion fun h => suppV (Y0 (ω h))

/-- `K = D ∪ ⋃_h suppV Y_h`. -/
def Kset (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (ω : Fin c → Ω0 ν) : Finset (Fin m) :=
  D ∪ Finset.univ.biUnion fun h => suppV (Y0 (ω h))

/-- `J_i` depends only on `ω_{-i}`. -/
lemma Jset_update (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c)
    (ω : Fin c → Ω0 ν) (x : Ω0 ν) : Jset ν D i (Function.update ω i x) = Jset ν D i ω := by
  unfold Jset
  congr 1
  exact Finset.biUnion_congr rfl (fun h hh => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hh)])

lemma Jset_subset_Kset (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c)
    (ω : Fin c → Ω0 ν) : Jset ν D i ω ⊆ Kset ν D ω := by
  intro x hx
  unfold Jset at hx
  unfold Kset
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union_left _ h
  · obtain ⟨h', _, hx'⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h', Finset.mem_univ _, hx'⟩)

lemma Kset_sdiff_subset (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c)
    (ω : Fin c → Ω0 ν) : Kset ν D ω \ Jset ν D i ω ⊆ suppV (Y0 (ω i)) := by
  intro x hx
  rw [Finset.mem_sdiff] at hx
  obtain ⟨hK, hJ⟩ := hx
  unfold Kset at hK
  rcases Finset.mem_union.mp hK with h | h
  · exact absurd (Finset.mem_union_left _ h) hJ
  · obtain ⟨h', _, hx'⟩ := Finset.mem_biUnion.mp h
    by_cases hh : h' = i
    · rw [← hh]
      exact hx'
    · exact absurd (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨h', Finset.mem_erase.mpr ⟨hh, Finset.mem_univ _⟩, hx'⟩)) hJ

/-- `|K \ J_i| ≤ |suppV Y_i| ≤ w`. -/
lemma card_Kset_sdiff_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c)
    (ω : Fin c → Ω0 ν) : ((Kset ν D ω \ Jset ν D i ω).card : ℝ) ≤ (k : ℝ) * u :=
  le_trans (by exact_mod_cast Finset.card_le_card (Kset_sdiff_subset ν D i ω))
    (card_supp_Y0_le (ω i))

lemma card_Jset_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {c : ℕ} (i : Fin c)
    (ω : Fin c → Ω0 ν) :
    ((Jset ν D i ω).card : ℝ) ≤ D.card + c * ((k : ℝ) * u) := by
  have h1 : (D ∪ (Finset.univ.erase i).biUnion fun h => suppV (Y0 (ω h))).card ≤
      D.card + ∑ h ∈ Finset.univ.erase i, (suppV (Y0 (ω h))).card :=
    le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _)
  have h2 : ((Jset ν D i ω).card : ℝ) ≤
      D.card + ∑ h ∈ Finset.univ.erase i, ((suppV (Y0 (ω h))).card : ℝ) := by
    unfold Jset
    exact_mod_cast h1
  have h3 : ∑ h ∈ Finset.univ.erase i, ((suppV (Y0 (ω h))).card : ℝ) ≤
      ∑ h : Fin c, ((k : ℝ) * u) :=
    le_trans (Finset.sum_le_sum fun h _ => card_supp_Y0_le (ω h))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => by positivity))
  have h4 : ∑ h : Fin c, ((k : ℝ) * u) = c * ((k : ℝ) * u) := by simp
  linarith

/-- `J_i` is permitted: `|J_i| ≤ 3 c w e^{a/4}` (for `a ≥ 0`, `c ≥ 1`, `D` the set of `θ = e^{-a/4}/c`). -/
lemma card_Jset_permitted (ν : TypeDist Zs k u) {c : ℕ} (hc : 0 < c) (a : ℝ) (ha : 0 ≤ a)
    (i : Fin c) (ω : Fin c → Ω0 ν) :
    ((Jset ν (Dset ν (Real.exp (-(a / 4)) / c)) i ω).card : ℝ) ≤
      3 * c * ((k : ℝ) * u) * Real.exp (a / 4) := by
  have h1 := card_Jset_le ν (Dset ν (Real.exp (-(a / 4)) / c)) i ω
  have h2 := card_Dset_le ν hc a
  have hE : 1 ≤ Real.exp (a / 4) := Real.one_le_exp (by linarith)
  have hX : 0 ≤ (c : ℝ) * ((k : ℝ) * u) := by positivity
  have h3 : (c : ℝ) * ((k : ℝ) * u) ≤ (c : ℝ) * ((k : ℝ) * u) * Real.exp (a / 4) :=
    le_mul_of_one_le_right hX hE
  nlinarith

/-! ## The bad indices -/

lemma expect_finsum {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {ι : Type*} (s : Finset ι)
    (f : ι → Ω → ℝ) : P.expect (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, P.expect (f j) := by
  simp only [FinProb.expect, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Expected number of bad indices.** If `J_i` is always permitted and the type law gives bad
probability at most `β` on every permitted set, the expected number of indices `i` with `T_i` bad
on `J_i` is at most `β c`. Here `G τ J` is the predicate "`τ` is good on `J`". -/
theorem expect_bad_le (ν : TypeDist Zs k u) {c : ℕ} (D : Finset (Fin m))
    (G : TypeT Zs k u → Finset (Fin m) → Prop) (perm : Finset (Fin m) → Prop) (β : ℝ)
    (hperm : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), perm (Jset ν D i ω))
    (hν : ∀ J, perm J → (∑ τ ∈ ν.supp, if G τ J then 0 else ν.wt τ) ≤ β) :
    ((P0 ν).pi c).expect (fun ω => ∑ i : Fin c, if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1)
      ≤ β * c := by
  have hone : ∀ i : Fin c, ((P0 ν).pi c).expect
      (fun ω => if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1) ≤ β := by
    intro i
    have hdec : ∀ ω : Fin c → Ω0 ν, (if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1) =
        ∑ J' : Finset (Fin m), (if G (T0 (ω i)) J' then (0 : ℝ) else 1) *
          (if Jset ν D i ω = J' then (1 : ℝ) else 0) := by
      intro ω
      simp [mul_ite, Finset.sum_ite_eq]
    have hind : ∀ J' : Finset (Fin m), ((P0 ν).pi c).expect
        (fun ω => (if G (T0 (ω i)) J' then (0 : ℝ) else 1) *
          (if Jset ν D i ω = J' then (1 : ℝ) else 0)) =
        (P0 ν).expect (fun a => if G (T0 a) J' then (0 : ℝ) else 1) *
          ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) := by
      intro J'
      refine FinProb.expect_pi_indep (P0 ν) c i (fun a => if G (T0 a) J' then (0 : ℝ) else 1)
        (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) ?_
      intro ω a
      simp only [Jset_update]
    have hEg : ∀ J' : Finset (Fin m),
        0 ≤ ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) := by
      intro J'
      unfold FinProb.expect
      exact Finset.sum_nonneg fun ω _ =>
        mul_nonneg (((P0 ν).pi c).nonneg ω) (ite_nonneg zero_le_one le_rfl)
    have hterm : ∀ J' : Finset (Fin m),
        (P0 ν).expect (fun a => if G (T0 a) J' then (0 : ℝ) else 1) *
          ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) ≤
        β * ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) := by
      intro J'
      by_cases hp : perm J'
      · refine mul_le_mul_of_nonneg_right ?_ (hEg J')
        have e := expect_P0 ν (fun τ => if G τ J' then (0 : ℝ) else 1)
        have e2 : (∑ τ ∈ ν.supp, ν.wt τ * (if G τ J' then (0 : ℝ) else 1)) =
            ∑ τ ∈ ν.supp, if G τ J' then 0 else ν.wt τ :=
          Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp
        rw [e, e2]
        exact hν J' hp
      · have hz : ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) = 0 := by
          unfold FinProb.expect
          refine Finset.sum_eq_zero fun ω _ => ?_
          have hne : Jset ν D i ω ≠ J' := fun h => hp (h ▸ hperm i ω)
          simp [hne]
        rw [hz]
        simp
    have hsum1 : ∑ J' : Finset (Fin m),
        ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) = 1 := by
      have this : ∀ ω : Fin c → Ω0 ν,
          (∑ J' : Finset (Fin m), if Jset ν D i ω = J' then (1 : ℝ) else 0) = 1 := by
        intro ω
        simp
      calc ∑ J' : Finset (Fin m),
            ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0)
          = ((P0 ν).pi c).expect (fun ω => ∑ J' : Finset (Fin m),
              if Jset ν D i ω = J' then (1 : ℝ) else 0) :=
            (expect_finsum ((P0 ν).pi c) Finset.univ
              (fun J' ω => if Jset ν D i ω = J' then (1 : ℝ) else 0)).symm
        _ = ((P0 ν).pi c).expect (fun _ => (1 : ℝ)) := congrArg _ (funext this)
        _ = 1 := ((P0 ν).pi c).expect_const 1
    calc ((P0 ν).pi c).expect (fun ω => if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1)
        = ((P0 ν).pi c).expect (fun ω => ∑ J' : Finset (Fin m),
            (if G (T0 (ω i)) J' then (0 : ℝ) else 1) *
              (if Jset ν D i ω = J' then (1 : ℝ) else 0)) :=
          congrArg ((P0 ν).pi c).expect (funext hdec)
      _ = ∑ J' : Finset (Fin m), ((P0 ν).pi c).expect (fun ω =>
            (if G (T0 (ω i)) J' then (0 : ℝ) else 1) * (if Jset ν D i ω = J' then (1 : ℝ) else 0)) :=
          expect_finsum ((P0 ν).pi c) Finset.univ _
      _ = ∑ J' : Finset (Fin m), (P0 ν).expect (fun a => if G (T0 a) J' then (0 : ℝ) else 1) *
            ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun J' _ => hind J'
      _ ≤ ∑ J' : Finset (Fin m),
            β * ((P0 ν).pi c).expect (fun ω => if Jset ν D i ω = J' then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun J' _ => hterm J'
      _ = β := by rw [← Finset.mul_sum, hsum1, mul_one]
  rw [expect_finsum ((P0 ν).pi c) Finset.univ
    (fun i ω => if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1)]
  calc ∑ i ∈ Finset.univ, ((P0 ν).pi c).expect
        (fun ω => if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1)
      ≤ ∑ _i : Fin c, β := Finset.sum_le_sum fun i _ => hone i
    _ = β * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Experiment
end LocalCount.Level
