import LocalCount.Level.CostM4

/-!
# Cost of `M6` (plan item E3d)

`M6` is the coset `Y_i + U'_i` as a subset of `ℚ^m`. Given `T_i`, `(I_i, b_i)` and `K` (all in the
prefix), the coset is the class of a member of `F_{I,b}` supported in `K`, modulo
`U' = U_{√R}(V_{I,b} ∩ E_K)`. Differences of such members lie in `V_{I,b} ∩ E_K`, their squared
norms are at most `w`, so `quot_count` at scale `Rq = √R` bounds the number of classes by
`exp(c₁ (w/Rq²) log(3 m Rq²/w))`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-- The class `F_{I,b}`: values of the representations of the type with `part I = b`. -/
def Fcl (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m) : Finset (IVec m) :=
  (τ.reps.filter fun ρ => ρ.part p.1 = p.2).image Rep.val

/-- Members of the class supported in `K`. -/
def FclK (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m) (K : Finset (Fin m)) : Finset (IVec m) :=
  (Fcl τ p).filter fun y => ∀ j, j ∉ K → y j = 0

/-- The coset `{v | y - v ∈ X}`. -/
def cosetOf (X : Sub m) (y : IVec m) : Set (Vec m) := {v | toVec y - v ∈ X}

/-- The cosets of members of the class supported in `K`. -/
def cosetsK (Uf : Sub m → Sub m) (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m)
    (K : Finset (Fin m)) : Finset (Set (Vec m)) :=
  (FclK τ p K).image (cosetOf (Uf (Vp τ p ⊓ E K)))

lemma mem_Fcl {τ : TypeT Zs k u} {p : Finset (Fin k) × IVec m} {y : IVec m} :
    y ∈ Fcl τ p ↔ ∃ ρ ∈ τ.reps, ρ.part p.1 = p.2 ∧ ρ.val = y := by
  unfold Fcl
  simp [Finset.mem_image, Finset.mem_filter, and_assoc]

lemma normSq_le_of_mem_Fcl {τ : TypeT Zs k u} {p : Finset (Fin k) × IVec m} {y : IVec m}
    (hy : y ∈ Fcl τ p) : normSq y ≤ (k : ℤ) * u := by
  obtain ⟨ρ, hρ, _, rfl⟩ := mem_Fcl.mp hy
  exact (mem_reps_prop (τ.sub hρ)).1

lemma diff_mem_Vp {τ : TypeT Zs k u} {p : Finset (Fin k) × IVec m} {y y' : IVec m}
    (hy : y ∈ Fcl τ p) (hy' : y' ∈ Fcl τ p) : toVec y - toVec y' ∈ Vp τ p := by
  obtain ⟨ρ, hρ, hp, rfl⟩ := mem_Fcl.mp hy
  obtain ⟨ρ', hρ', hp', rfl⟩ := mem_Fcl.mp hy'
  exact Submodule.subset_span ⟨ρ, hρ, ρ', hρ', hp, hp', rfl⟩

lemma coset_eq (X : Sub m) (y : IVec m) :
    cosetOf X y = {v | Submodule.mkQ X (toVec y) = Submodule.mkQ X v} := by
  ext v
  show toVec y - v ∈ X ↔ Submodule.mkQ X (toVec y) = Submodule.mkQ X v
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

lemma card_cosets_le (X : Sub m) (F : Finset (IVec m)) :
    (F.image (cosetOf X)).card ≤ classesMod F X := by
  unfold classesMod
  have : F.image (cosetOf X) = (F.image fun y => Submodule.mkQ X (toVec y)).image
      (fun q => {v : Vec m | q = Submodule.mkQ X v}) := by
    rw [Finset.image_image]
    refine Finset.image_congr fun y _ => ?_
    exact coset_eq X y
  rw [this]
  exact Finset.card_image_le

/-- **Number of cosets (quotient count at scale `Rq`).** -/
theorem card_cosetsK_le (L : LatticeFacts) {Rq : ℝ} (hRq : 1 ≤ Rq) (Uf : Sub m → Sub m)
    (hUf : ∀ W, Uf W = L.U Rq W) (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m)
    (K : Finset (Fin m)) (hs1 : 1 ≤ (k : ℝ) * u) (hsm : (k : ℝ) * u ≤ m) :
    ((cosetsK Uf τ p K).card : ℝ) ≤
      Real.exp (c1 * (((k : ℝ) * u) / Rq ^ 2) * Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u))) := by
  set s : ℝ := (k : ℝ) * u with hs
  have hs0 : 0 < s := by linarith
  have hr : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  have h := L.quot_count Rq hRq (Vp τ p ⊓ E K) (FclK τ p K) (Real.sqrt s)
    (by rw [hr]; exact hs1) (by rw [hr]; exact hsm)
    (fun y hy => by
      rw [hr]
      have : normSq y ≤ (k : ℤ) * u := normSq_le_of_mem_Fcl (Finset.mem_filter.mp hy).1
      exact_mod_cast this)
    (fun y hy y' hy' => by
      have hy1 := Finset.mem_filter.mp hy
      have hy2 := Finset.mem_filter.mp hy'
      refine ⟨diff_mem_Vp hy1.1 hy2.1, ?_⟩
      rw [Proofs.mem_E_iff]
      intro j hj
      simp [toVec, hy1.2 j hj, hy2.2 j hj])
  rw [hr] at h
  calc ((cosetsK Uf τ p K).card : ℝ) ≤ (classesMod (FclK τ p K) (L.U Rq (Vp τ p ⊓ E K)) : ℝ) := by
        unfold cosetsK
        rw [hUf]
        exact_mod_cast card_cosets_le _ _
    _ ≤ _ := h

/-! ## The message -/

def S6 (Uf : Sub m → Sub m) {c : ℕ} (flags : Fin c → Bool) (τs : Fin c → TypeT Zs k u)
    (ps : Fin c → Finset (Fin k) × IVec m) (K : Finset (Fin m)) (i : Fin c) :
    Finset (Set (Vec m)) :=
  if flags i = true then {∅} else cosetsK Uf (τs i) (ps i) K

def inj6 {m k c : ℕ} : (Fin c → Set (Vec m)) → Msg m k c :=
  fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))))

lemma inj6_injective {m k c : ℕ} : Function.Injective (inj6 (m := m) (k := k) (c := c)) := by
  intro a b h
  simpa [inj6] using h

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

lemma mem_cosetsK_of_good (ω : Fin c → Ω0 ν) (i : Fin c)
    (hb : ¬ bad (T0 (ω i)) (Jset ν D i ω)) :
    msg6 bad Iof Uf D ω i ∈ cosetsK Uf (T0 (ω i)) (msg5 bad Iof D ω i) (Kset ν D ω) := by
  have e5 : msg5 bad Iof D ω i = (Iof (T0 (ω i)) (Jset ν D i ω),
      (R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω))) := by
    unfold msg5
    rw [if_neg hb]
  have e6 : msg6 bad Iof Uf D ω i =
      cosetOf (Uf (Vp (T0 (ω i)) (msg5 bad Iof D ω i) ⊓ E (Kset ν D ω))) (Y0 (ω i)) := by
    unfold msg6
    rw [if_neg hb]
    rfl
  rw [e6]
  unfold cosetsK
  refine Finset.mem_image_of_mem _ ?_
  unfold FclK
  rw [Finset.mem_filter]
  refine ⟨?_, ?_⟩
  · rw [mem_Fcl]
    refine ⟨R0 (ω i), R0_mem (ω i), ?_, rfl⟩
    rw [e5]
  · intro j hj
    by_contra hne
    apply hj
    unfold Kset
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by
      simp [suppV, hne]⟩)

/-- **Cost of `M6`.** `Uf = U_{Rq}`, `Rq = √R`:
`H(M6 | T, M1..M5) ≤ c · c₁ (w/Rq²) log(3 m Rq²/w)`. -/
theorem cost6 (L : LatticeFacts) {Rq : ℝ} (hRq : 1 ≤ Rq) (hUf : ∀ W, Uf W = L.U Rq W)
    (hs1 : 1 ≤ (k : ℝ) * u) (hsm : (k : ℝ) * u ≤ m) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 5)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 5) ≤
      c * (c1 * (((k : ℝ) * u) / Rq ^ 2) * Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u))) := by
  have hs0 : 0 < (k : ℝ) * u := by linarith
  have hmem6 : ∀ (ω : Fin c → Ω0 ν) (i : Fin c),
      msg6 bad Iof Uf D ω i ∈
        S6 Uf (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (Kset ν D ω) i := by
    intro ω i
    by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
    · have hf := (flag_true_iff bad D ω i).mpr hb
      unfold S6
      rw [if_pos hf]
      simp [msg6, hb]
    · have hf : ¬ msgFlags bad D ω i = true := fun h => hb ((flag_true_iff bad D ω i).mp h)
      unfold S6
      rw [if_neg hf]
      exact mem_cosetsK_of_good bad Iof Uf D ω i hb
  let B : (Fin c → Ω0 ν) → Finset (Msg m k c) := fun ω =>
    (Fintype.piFinset (S6 Uf (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (Kset ν D ω))).image
      inj6
  have hmem : ∀ ω, Mseq bad Iof Uf D ρ0 ω 5 ∈ B ω := fun ω =>
    Finset.mem_image.mpr ⟨msg6 bad Iof Uf D ω, Fintype.mem_piFinset.mpr (hmem6 ω), rfl⟩
  have hinv : ∀ ω ω', pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 5 ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 5 ω → B ω' = B ω := by
    intro ω ω' h
    have hu := pre_unpack bad Iof Uf D ρ0 h
    have hf := mseq_flags bad Iof Uf D ρ0 (j := 5) (by norm_num) hu.2
    have h5 := mseq_5 bad Iof Uf D ρ0 (j := 5) (by norm_num) hu.2
    have hK := kset_of_prefix bad Iof Uf D ρ0 (j := 5) (by norm_num) hu.2
    show (Fintype.piFinset (S6 Uf (msgFlags bad D ω') (tvec ω') (msg5 bad Iof D ω')
        (Kset ν D ω'))).image inj6 =
      (Fintype.piFinset (S6 Uf (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω)
        (Kset ν D ω))).image inj6
    rw [hf, hu.1, h5, hK]
  have h1 := ((P0 ν).pi c).condEnt_le_log_inv _ _ B hmem hinv
  refine h1.trans ?_
  have hX : 0 ≤ c1 * (((k : ℝ) * u) / Rq ^ 2) * Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u)) := by
    have hc1 : 0 < c1 := by unfold c1; positivity
    have hR2 : 1 ≤ Rq ^ 2 := by nlinarith
    refine mul_nonneg (mul_nonneg hc1.le (by positivity)) (Real.log_nonneg ?_)
    rw [le_div_iff₀ hs0]
    nlinarith [mul_le_mul_of_nonneg_left hR2 (by linarith : (0 : ℝ) ≤ m)]
  have hB : ∀ ω, Real.log ((B ω).card : ℝ) ≤
      c * (c1 * (((k : ℝ) * u) / Rq ^ 2) * Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u))) := by
    intro ω
    have hcard : (B ω).card = (Fintype.piFinset
        (S6 Uf (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (Kset ν D ω))).card :=
      Finset.card_image_of_injective _ inj6_injective
    rw [hcard, log_card_piFinset _ (msg6 bad Iof Uf D ω) (hmem6 ω)]
    calc ∑ i, Real.log ((S6 Uf (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (Kset ν D ω) i).card : ℝ)
        ≤ ∑ _i : Fin c, (c1 * (((k : ℝ) * u) / Rq ^ 2) *
            Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hf : msgFlags bad D ω i = true
          · unfold S6
            rw [if_pos hf]
            simpa using hX
          · unfold S6
            rw [if_neg hf]
            have hb : ¬ bad (T0 (ω i)) (Jset ν D i ω) := fun h => hf ((flag_true_iff bad D ω i).mpr h)
            have hne : 0 < (cosetsK Uf (T0 (ω i)) (msg5 bad Iof D ω i) (Kset ν D ω)).card :=
              Finset.card_pos.mpr ⟨_, mem_cosetsK_of_good bad Iof Uf D ω i hb⟩
            have hq := card_cosetsK_le L hRq Uf hUf (T0 (ω i)) (msg5 bad Iof D ω i) (Kset ν D ω)
              hs1 hsm
            exact (Real.log_le_iff_le_exp (by exact_mod_cast hne)).mpr hq
      _ = c * (c1 * (((k : ℝ) * u) / Rq ^ 2) * Real.log (3 * m * Rq ^ 2 / ((k : ℝ) * u))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ _ := FinProb.expect_mono _ _ _ hB
    _ = _ := FinProb.expect_const _ _

end Experiment
end LocalCount.Level
