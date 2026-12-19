import LocalCount.Defs
import LocalCount.Adaptive.Defs

/-!
# Lemma 7.1, finite form: the initial weight sum over labelled walks (M2b)

A labelled walk of length `s` in a finite set `X` of codewords is a tuple `x : Fin (s+1) → X` with
`x 0 ∈ R` and `x i ≠ x (i+1)`, together with a nondecreasing deadline map `τ : Fin s → Fin T`.
The step cost is `a (x i) (x (i+1))` (in the paper, `a x y = |D(x,y)|`), and the initial weight is
`|R|⁻¹ 2^{-T} exp (-2 λ Σ a)`.  Hypothesis: `Σ_{y ≠ x} exp (-λ a x y) ≤ 1/2` for every `x`.
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

open Classical

/-- Number of nondecreasing maps `Fin s → Fin T` is at most `2^(s+T-1)`. -/
lemma card_monotone_le (s T : ℕ) (hT : 1 ≤ T) :
    (univ.filter (fun τ : Fin s → Fin T => Monotone τ)).card ≤ 2 ^ (s + T - 1) := by
  have key : ∀ τ : Fin s → Fin T, Monotone τ →
      StrictMono (fun i : Fin s => (τ i : ℕ) + (i : ℕ)) := by
    intro τ hτ i j hij
    have h1 : (τ i : ℕ) ≤ (τ j : ℕ) := hτ hij.le
    have h2 : (i : ℕ) < (j : ℕ) := hij
    show (τ i : ℕ) + (i : ℕ) < (τ j : ℕ) + (j : ℕ)
    omega
  calc (univ.filter (fun τ : Fin s → Fin T => Monotone τ)).card
      ≤ (powerset (range (s + T - 1))).card := by
        apply Finset.card_le_card_of_injOn
          (fun τ : Fin s → Fin T => (univ : Finset (Fin s)).image (fun i : Fin s => (τ i : ℕ) + (i : ℕ)))
        · intro τ _
          simp only [mem_coe, mem_powerset]
          intro m hm
          obtain ⟨i, _, rfl⟩ := mem_image.mp hm
          have h1 : (τ i : ℕ) < T := (τ i).isLt
          have h2 : (i : ℕ) < s := i.isLt
          simp only [mem_range]
          omega
        · intro τ hτ τ' hτ' h
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hτ hτ'
          have k1 := key τ hτ
          have k2 := key τ' hτ'
          have hc : ((univ : Finset (Fin s)).image (fun i : Fin s => (τ i : ℕ) + (i : ℕ))).card = s := by
            rw [card_image_of_injective _ k1.injective]; simp
          have e1 := Finset.orderEmbOfFin_unique hc
            (fun x => mem_image_of_mem _ (mem_univ x)) k1
          have e2 := Finset.orderEmbOfFin_unique hc
            (fun x => by
              show (τ' x : ℕ) + (x : ℕ) ∈ _
              have : (τ' x : ℕ) + (x : ℕ) ∈
                  (univ : Finset (Fin s)).image (fun i : Fin s => (τ' i : ℕ) + (i : ℕ)) :=
                mem_image_of_mem _ (mem_univ x)
              simpa only [h] using this) k2
          funext i
          have := congrFun (e1.trans e2.symm) i
          apply Fin.ext
          try simp only at this
          omega
    _ = 2 ^ (s + T - 1) := by rw [card_powerset, card_range]

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A walk of length `s` from the root set `R`. -/
def IsWalk (R : Finset X) {s : ℕ} (x : Fin (s + 1) → X) : Prop :=
  x 0 ∈ R ∧ ∀ i : Fin s, x i.castSucc ≠ x i.succ

/-- Total step cost of a walk. -/
def stepSum (a : X → X → ℝ) {s : ℕ} (x : Fin (s + 1) → X) : ℝ :=
  ∑ i : Fin s, a (x i.castSucc) (x i.succ)

lemma isWalk_snoc (R : Finset X) {s : ℕ} (x' : Fin (s + 1) → X) (y : X) :
    IsWalk R (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X)
      ↔ IsWalk R x' ∧ x' (Fin.last s) ≠ y := by
  have h0 : (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X) 0 = x' 0 := by
    have : (0 : Fin (s + 1 + 1)) = Fin.castSucc (0 : Fin (s + 1)) := rfl
    rw [this]; simp
  have hstep : (∀ i : Fin (s + 1),
        (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X) i.castSucc
          ≠ (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X) i.succ)
      ↔ (∀ i : Fin s, x' i.castSucc ≠ x' i.succ) ∧ x' (Fin.last s) ≠ y := by
    rw [Fin.forall_fin_succ']
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  unfold IsWalk
  rw [h0, hstep]
  tauto

lemma stepSum_snoc (a : X → X → ℝ) {s : ℕ} (x' : Fin (s + 1) → X) (y : X) :
    stepSum a (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X)
      = stepSum a x' + a (x' (Fin.last s)) y := by
  simp only [stepSum, Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last,
    Fin.snoc_last]

lemma sum_fin_one {β : Type*} [AddCommMonoid β] (F : (Fin 1 → X) → β) :
    ∑ x, F x = ∑ y : X, F (fun _ => y) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) X) F (fun y => F (fun _ => y)) ?_
  intro x
  show F x = F (fun _ => x default)
  congr 1
  funext i
  exact congrArg x (Subsingleton.elim i default)

lemma walk_sum_le (a : X → X → ℝ) (lam : ℝ)
    (h : ∀ x : X, ∑ y ∈ univ.erase x, Real.exp (-(lam * a x y)) ≤ 1 / 2) (R : Finset X) :
    ∀ s : ℕ, ∑ x : Fin (s + 1) → X,
        (if IsWalk R x then Real.exp (-(2 * lam * stepSum a x)) else 0)
      ≤ (R.card : ℝ) * (1 / 4) ^ s := by
  have hsq : ∀ z : X, ∑ y ∈ univ.erase z,
      Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y)) ≤ 1 / 4 := by
    intro z
    have hS := h z
    have hnn : 0 ≤ ∑ y ∈ univ.erase z, Real.exp (-(lam * a z y)) :=
      Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)
    calc ∑ y ∈ univ.erase z, Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))
        ≤ ∑ y ∈ univ.erase z, Real.exp (-(lam * a z y))
            * (∑ y ∈ univ.erase z, Real.exp (-(lam * a z y))) := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun y => Real.exp (-(lam * a z y)))
              (fun _ _ => (Real.exp_pos _).le) hy) (Real.exp_pos _).le
      _ = (∑ y ∈ univ.erase z, Real.exp (-(lam * a z y)))
            * (∑ y ∈ univ.erase z, Real.exp (-(lam * a z y))) := by rw [← Finset.sum_mul]
      _ ≤ 1 / 4 := by nlinarith
  intro s
  induction s with
  | zero =>
    rw [sum_fin_one]
    have hb : ∀ y : X, (if IsWalk R (fun _ : Fin 1 => y) then
        Real.exp (-(2 * lam * stepSum a (fun _ : Fin 1 => y))) else 0)
        = if y ∈ R then (1 : ℝ) else 0 := by
      intro y
      have h1 : IsWalk R (fun _ : Fin 1 => y) ↔ y ∈ R := by simp [IsWalk]
      have h2 : stepSum a (fun _ : Fin 1 => y) = 0 := by simp [stepSum]
      simp only [h1, h2]
      simp
    simp only [hb]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    simp
  | succ s ih =>
    have e : ∑ x : Fin (s + 1 + 1) → X,
          (if IsWalk R x then Real.exp (-(2 * lam * stepSum a x)) else 0)
        = ∑ p : X × (Fin (s + 1) → X),
          (if IsWalk R (Fin.snoc (α := fun _ => X) p.2 p.1 : Fin (s + 1 + 1) → X) then
            Real.exp (-(2 * lam * stepSum a
              (Fin.snoc (α := fun _ => X) p.2 p.1 : Fin (s + 1 + 1) → X))) else 0) := by
      refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (s + 1 + 1) => X)).symm _ _ ?_
      intro x
      have := (Fin.snocEquiv (fun _ : Fin (s + 1 + 1) => X)).apply_symm_apply x
      simp only [Fin.snocEquiv_apply] at this
      rw [this]
    rw [e, Fintype.sum_prod_type_right]
    have pt : ∀ x' : Fin (s + 1) → X,
        ∑ y : X, (if IsWalk R (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X) then
            Real.exp (-(2 * lam * stepSum a
              (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X))) else 0)
          ≤ (if IsWalk R x' then Real.exp (-(2 * lam * stepSum a x')) else 0) * (1 / 4) := by
      intro x'
      by_cases hx : IsWalk R x'
      · simp only [hx, if_true]
        set z := x' (Fin.last s) with hz
        set c := Real.exp (-(2 * lam * stepSum a x')) with hc
        have hcpos : 0 < c := Real.exp_pos _
        have hterm : ∀ y : X, (if IsWalk R (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X)
            then Real.exp (-(2 * lam * stepSum a
              (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X))) else 0)
            = if z ≠ y then c * (Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))) else 0 := by
          intro y
          rw [isWalk_snoc, stepSum_snoc, ← hz]
          by_cases hy : z = y
          · simp [hy]
          · have : Real.exp (-(2 * lam * (stepSum a x' + a z y)))
                = c * (Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))) := by
              rw [hc, ← Real.exp_add, ← Real.exp_add]
              congr 1
              ring
            simp [hx, hy, this]
        simp only [hterm]
        have hz0 : (if z ≠ z then c * (Real.exp (-(lam * a z z)) * Real.exp (-(lam * a z z))) else 0)
            = 0 := by simp
        have hs : ∑ x ∈ (univ : Finset X).erase z,
            (if z ≠ x then c * (Real.exp (-(lam * a z x)) * Real.exp (-(lam * a z x))) else 0)
            = ∑ x : X, (if z ≠ x then c * (Real.exp (-(lam * a z x)) * Real.exp (-(lam * a z x))) else 0) :=
          Finset.sum_erase _ hz0
        rw [← hs]
        have hcongr : ∑ y ∈ univ.erase z,
            (if z ≠ y then c * (Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))) else 0)
            = ∑ y ∈ univ.erase z, c * (Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))) := by
          apply Finset.sum_congr rfl
          intro y hy
          have : z ≠ y := fun e => (Finset.ne_of_mem_erase hy) e.symm
          simp [this]
        rw [hcongr, ← Finset.mul_sum]
        calc c * ∑ y ∈ univ.erase z, Real.exp (-(lam * a z y)) * Real.exp (-(lam * a z y))
            ≤ c * (1 / 4) := mul_le_mul_of_nonneg_left (hsq z) hcpos.le
          _ = c * (1 / 4) := rfl
      · have h0 : ∀ y : X, (if IsWalk R (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X)
            then Real.exp (-(2 * lam * stepSum a
              (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X))) else 0) = 0 := by
          intro y
          rw [if_neg]
          rw [isWalk_snoc]
          exact fun hh => hx hh.1
        simp [h0, hx]
    calc ∑ x' : Fin (s + 1) → X, ∑ y : X,
          (if IsWalk R (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X) then
            Real.exp (-(2 * lam * stepSum a
              (Fin.snoc (α := fun _ => X) x' y : Fin (s + 1 + 1) → X))) else 0)
        ≤ ∑ x' : Fin (s + 1) → X,
            (if IsWalk R x' then Real.exp (-(2 * lam * stepSum a x')) else 0) * (1 / 4) :=
          Finset.sum_le_sum (fun x' _ => pt x')
      _ = (∑ x' : Fin (s + 1) → X,
            (if IsWalk R x' then Real.exp (-(2 * lam * stepSum a x')) else 0)) * (1 / 4) := by
          rw [Finset.sum_mul]
      _ ≤ ((R.card : ℝ) * (1 / 4) ^ s) * (1 / 4) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = (R.card : ℝ) * (1 / 4) ^ (s + 1) := by ring

lemma geom_half (L : ℕ) : ∑ s ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ^ s = 1 - (1 / 2) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, pow_succ]
    ring

/-- M2b.  The initial weights of all labelled walks of lengths `1..L`, from a nonempty root set `R`,
with nondecreasing deadlines in `Fin T`, sum to at most `1/2`. -/
theorem walk_weight_sum_le (a : X → X → ℝ) (lam : ℝ)
    (h : ∀ x : X, ∑ y ∈ univ.erase x, Real.exp (-(lam * a x y)) ≤ 1 / 2)
    (R : Finset X) (hR : R.Nonempty) {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    ∑ s ∈ Finset.Icc 1 L, ∑ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin T,
      (if IsWalk R x ∧ Monotone τ then
        (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ T * Real.exp (-(2 * lam * stepSum a x)) else 0)
      ≤ 1 / 2 := by
  have hRpos : (0 : ℝ) < R.card := by exact_mod_cast hR.card_pos
  obtain ⟨T', rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
  have hper : ∀ s : ℕ, ∑ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin (T' + 1),
      (if IsWalk R x ∧ Monotone τ then
        (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (T' + 1) * Real.exp (-(2 * lam * stepSum a x)) else 0)
      ≤ (1 / 2) * (1 / 2 : ℝ) ^ s := by
    intro s
    set K : ℝ := (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (T' + 1) with hK
    have hKpos : 0 < K := by rw [hK]; positivity
    set cnt : ℝ := ((univ.filter (fun τ : Fin s → Fin (T' + 1) => Monotone τ)).card : ℝ) with hcnt
    have hcntle : cnt ≤ 2 ^ (s + T') := by
      have := card_monotone_le s (T' + 1) (by omega)
      have h2 : s + (T' + 1) - 1 = s + T' := by omega
      rw [h2] at this
      rw [hcnt]
      exact_mod_cast this
    have hx : ∀ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin (T' + 1),
        (if IsWalk R x ∧ Monotone τ then K * Real.exp (-(2 * lam * stepSum a x)) else 0)
        = K * cnt * (if IsWalk R x then Real.exp (-(2 * lam * stepSum a x)) else 0) := by
      intro x
      by_cases hw : IsWalk R x
      · simp only [hw, true_and, if_true]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcnt]
        ring
      · simp [hw]
    calc ∑ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin (T' + 1),
          (if IsWalk R x ∧ Monotone τ then K * Real.exp (-(2 * lam * stepSum a x)) else 0)
        = ∑ x : Fin (s + 1) → X, K * cnt *
            (if IsWalk R x then Real.exp (-(2 * lam * stepSum a x)) else 0) :=
          Finset.sum_congr rfl (fun x _ => hx x)
      _ = K * cnt * ∑ x : Fin (s + 1) → X,
            (if IsWalk R x then Real.exp (-(2 * lam * stepSum a x)) else 0) := by
          rw [Finset.mul_sum]
      _ ≤ K * cnt * ((R.card : ℝ) * (1 / 4) ^ s) :=
          mul_le_mul_of_nonneg_left (walk_sum_le a lam h R s) (by positivity)
      _ ≤ K * 2 ^ (s + T') * ((R.card : ℝ) * (1 / 4) ^ s) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hcntle hKpos.le
      _ = (1 / 2) * (1 / 2 : ℝ) ^ s := by
          rw [hK]
          have h2 : (2 : ℝ) ^ (s + T') * (1 / 2) ^ T' = 2 ^ s := by
            rw [pow_add, mul_assoc, ← mul_pow]; norm_num
          have h4 : (1 / 4 : ℝ) ^ s = (1 / 2) ^ s * (1 / 2) ^ s := by
            rw [← mul_pow]; norm_num
          have h3 : (2 : ℝ) ^ s * (1 / 2) ^ s = 1 := by rw [← mul_pow]; norm_num
          have e : (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (T' + 1) * 2 ^ (s + T') * ((R.card : ℝ) * (1 / 4) ^ s)
              = (1 / 2) * ((2 : ℝ) ^ (s + T') * (1 / 2) ^ T') * (1 / 2) ^ s * (1 / 2) ^ s
                * ((R.card : ℝ)⁻¹ * R.card) := by
            rw [h4, pow_succ]; ring
          rw [e, h2, inv_mul_cancel₀ hRpos.ne']
          calc (1 / 2 : ℝ) * 2 ^ s * (1 / 2) ^ s * (1 / 2) ^ s * 1
              = (1 / 2) * ((2 : ℝ) ^ s * (1 / 2) ^ s) * (1 / 2) ^ s := by ring
            _ = (1 / 2) * (1 / 2) ^ s := by rw [h3]; ring
  calc ∑ s ∈ Finset.Icc 1 L, ∑ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin (T' + 1),
        (if IsWalk R x ∧ Monotone τ then
          (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ (T' + 1) * Real.exp (-(2 * lam * stepSum a x)) else 0)
      ≤ ∑ s ∈ Finset.Icc 1 L, (1 / 2) * (1 / 2 : ℝ) ^ s :=
        Finset.sum_le_sum (fun s _ => hper s)
    _ = (1 / 2) * (1 - (1 / 2) ^ L) := by rw [← Finset.mul_sum, geom_half]
    _ ≤ 1 / 2 := by
        have : (0 : ℝ) ≤ (1 / 2) ^ L := by positivity
        nlinarith

end LocalCount.Adaptive
