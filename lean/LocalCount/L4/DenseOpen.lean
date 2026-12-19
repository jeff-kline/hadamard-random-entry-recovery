import LocalCount.L4.DenseL1
import LocalCount.Level.Proofs.Anchors

/-!
# The dense-sum bound after an opening (plan §3, second half)

If every unanchored list consists of `R`-cheap vectors on `W = W_S`, then
`H_k(𝒞) ≤ (log(2t+2) + ν)/u + c₁ R⁻² log(3mR²/w)` with `w = k u`, `ν = max(0, Cnu) m^{2/5} log⁴(3m)`.

Proof: choose one representation per distinct sum `y`; record, per summand, its sign and either a zero
marker or a row label and the class of the sign vector modulo `orth U`. A largest fibre of this record
map has differences in `W ∩ orth U`; `quot_count` bounds its classes modulo `U`, and
`U ∩ orth U = 0` makes the classes distinct elements.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma dotLin_apply' (u v : Vec m) : dotLin u v = ∑ i, u i * v i := by
  unfold dotLin
  simp [LinearMap.sum_apply]

lemma mem_orth' {U : Sub m} {v : Vec m} : v ∈ orth U ↔ ∀ u ∈ U, ∑ i, u i * v i = 0 := by
  unfold orth
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, dotLin_apply']

lemma mem_perp' {x : IVec m} {v : Vec m} : v ∈ perp x ↔ ∑ i, (x i : ℚ) * v i = 0 := by
  unfold perp
  rw [LinearMap.mem_ker, dotLin_apply']
  rfl

lemma inter_orth_zero {U : Sub m} {v : Vec m} (h1 : v ∈ U) (h2 : v ∈ orth U) : v = 0 := by
  have h := (mem_orth'.mp h2) v h1
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).mp h
  funext i
  have := h0 i (Finset.mem_univ _)
  simpa using this

lemma normSq_sign {x : IVec m} (hx : IsSign x) : normSq x = m := by
  unfold normSq
  have : ∀ i, x i ^ 2 = 1 := by
    intro i
    rcases hx i with h | h <;> rw [h] <;> norm_num
  simp [this]

lemma sign_mem_box {x : IVec m} (hx : IsSign x) (hm : 1 ≤ m) : x ∈ box m m := by
  unfold Level.box
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  rcases hx i with h | h <;> rw [h] <;> constructor <;> omega

lemma two_chg {x h : IVec m} (hx : IsSign x) (hh : IsSign h) (k : Fin m) :
    2 * chg x h k = x k - h k := by
  have h1 := hx k
  have h2 := hh k
  have e : chg x h k = (x k - h k) / 2 := rfl
  rw [e]
  omega

lemma toVec_sum {ι : Type*} (s : Finset ι) (f : ι → IVec m) :
    toVec (∑ l ∈ s, f l) = ∑ l ∈ s, toVec (f l) := by
  funext i
  simp [toVec, Finset.sum_apply]

lemma toVec_smul (c : ℤ) (x : IVec m) : toVec (c • x) = (c : ℚ) • toVec x := by
  funext i
  simp [toVec]

lemma toVec_sub (x y : IVec m) : toVec (x - y) = toVec x - toVec y := by
  funext i
  simp [toVec]

def pickRow (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m))
    (z : IVec m) : Option (Fin t × IVec m) :=
  if h : ∃ p : Fin t × IVec m, p.1 ∉ S ∧ p.2 ∈ C p.1 ∧ z = chg p.2 (P.h p.1) then
    some h.choose else none

lemma pickRow_some {P : RowProblem m t} {S : Finset (Fin t)} {C : Fin t → Finset (IVec m)}
    {z : IVec m} {p : Fin t × IVec m} (h : pickRow P S C z = some p) :
    p.1 ∉ S ∧ p.2 ∈ C p.1 ∧ z = chg p.2 (P.h p.1) := by
  unfold pickRow at h
  by_cases hex : ∃ p : Fin t × IVec m, p.1 ∉ S ∧ p.2 ∈ C p.1 ∧ z = chg p.2 (P.h p.1)
  · rw [dif_pos hex] at h
    have := Option.some.inj h
    rw [← this]
    exact hex.choose_spec
  · rw [dif_neg hex] at h
    exact absurd h (by simp)

lemma pickRow_none {P : RowProblem m t} {S : Finset (Fin t)} {C : Fin t → Finset (IVec m)}
    {z : IVec m} (hz : z ∈ Zset P S C) (h : pickRow P S C z = none) : z = 0 := by
  by_contra hne
  unfold Zset at hz
  rw [Finset.mem_insert] at hz
  rcases hz with hz | hz
  · exact hne hz
  · rw [Finset.mem_biUnion] at hz
    obtain ⟨i, hi, hz⟩ := hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
    have hex : ∃ p : Fin t × IVec m, p.1 ∉ S ∧ p.2 ∈ C p.1 ∧ chg x (P.h i) = chg p.2 (P.h p.1) :=
      ⟨(i, x), hi', hx, rfl⟩
    unfold pickRow at h
    rw [dif_pos hex] at h
    exact absurd h (by simp)

lemma rep_z_mem {Z : Finset (IVec m)} {k u : ℕ} {ρ : Rep m k} (h : ρ ∈ Level.reps Z k u)
    (l : Fin k) : ρ.z l ∈ Z := by
  unfold Level.reps at h
  obtain ⟨hρ, _⟩ := Finset.mem_filter.mp h
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hρ
  have := (Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2) l
  exact this

lemma rep_val_normSq {Z : Finset (IVec m)} {k u : ℕ} {ρ : Rep m k} (h : ρ ∈ Level.reps Z k u) :
    normSq ρ.val ≤ (k : ℤ) * u := by
  unfold Level.reps at h
  have := (Finset.mem_filter.mp h).2
  exact_mod_cast this

/-- Two summands with the same record have difference in `W ⊓ orth U`. -/
lemma z_diff_mem (P : RowProblem m t) (S : Finset (Fin t)) (v : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P v S i) (U : Sub m)
    (z z' : IVec m) (hz : z ∈ Zset P S C) (hz' : z' ∈ Zset P S C)
    (hrec : (pickRow P S C z).map (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2))) =
      (pickRow P S C z').map (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2)))) :
    toVec z - toVec z' ∈ WS v S ⊓ orth U := by
  cases hp : pickRow P S C z with
  | none =>
    cases hp' : pickRow P S C z' with
    | none =>
      have h0 := pickRow_none hz hp
      have h0' := pickRow_none hz' hp'
      rw [h0, h0']
      simp
    | some p' =>
      rw [hp, hp'] at hrec
      simp at hrec
  | some p =>
    cases hp' : pickRow P S C z' with
    | none =>
      rw [hp, hp'] at hrec
      simp at hrec
    | some p' =>
      rw [hp, hp'] at hrec
      obtain ⟨i, x⟩ := p
      obtain ⟨i', x'⟩ := p'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrec
      obtain ⟨rfl, h2⟩ := hrec
      obtain ⟨hi, hx, hzeq⟩ := pickRow_some hp
      obtain ⟨_, hx', hzeq'⟩ := pickRow_some hp'
      simp only at hi hx hzeq hx' hzeq'
      have hxK := hC i hi hx
      have hxK' := hC i hi hx'
      simp only [K, Finset.mem_filter] at hxK hxK'
      have hxs := sign_of_mem_signVecs hxK.1
      have hxs' := sign_of_mem_signVecs hxK'.1
      have hdiffW : toVec x - toVec x' ∈ WS v S := by
        rw [Proofs.mem_WS]
        intro j hj
        rw [mem_perp']
        have e1 := hxK.2.2 j hj
        have e2 := hxK'.2.2 j hj
        have : ∑ k, (v j k : ℚ) * ((toVec x - toVec x') k) =
            ((∑ k, x k * v j k : ℤ) : ℚ) - ((∑ k, x' k * v j k : ℤ) : ℚ) := by
          push_cast
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          simp [toVec]
          ring
        rw [this, e1, e2]
        ring
      have hdiffO : toVec x - toVec x' ∈ orth U := (Submodule.Quotient.eq (orth U)).mp h2
      have hsm : toVec z - toVec z' = (1 / 2 : ℚ) • (toVec x - toVec x') := by
        funext k
        have e1 := two_chg hxs (P.h_sign i) k
        have e2 := two_chg hxs' (P.h_sign i) k
        have e1' : (2 : ℚ) * (chg x (P.h i) k : ℚ) = (x k : ℚ) - (P.h i k : ℚ) := by
          exact_mod_cast e1
        have e2' : (2 : ℚ) * (chg x' (P.h i) k : ℚ) = (x' k : ℚ) - (P.h i k : ℚ) := by
          exact_mod_cast e2
        rw [hzeq, hzeq']
        simp only [toVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [hsm]
      exact Submodule.smul_mem _ _ (Submodule.mem_inf.mpr ⟨hdiffW, hdiffO⟩)

/-- The dense-sum bound after an opening. -/
lemma Hk_open_le (L : LatticeFacts) (P : RowProblem m t) (hm : L.m0 ≤ m) {R : ℝ} (hR2 : 2 ≤ R)
    (hRm : R ≤ 2 * Real.log (3 * m) ^ 2) (S : Finset (Fin t)) (v : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P v S i)
    (hcheap : ∀ i, i ∉ S → ∀ x ∈ C i, Cheap L R (WS v S) x)
    (k : ℕ) (hk : 1 ≤ k) (hwm : k * P.u ≤ m) :
    Hk P S C k ≤
      (Real.log (2 * t + 2) +
          max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u +
        c1 / R ^ 2 * Real.log (3 * m * R ^ 2 / ((k : ℝ) * P.u)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
  have hw0 : (1 : ℝ) ≤ (k : ℝ) * P.u := by
    have : 1 ≤ k * P.u := Nat.mul_pos hk P.one_le_u
    exact_mod_cast this
  have hwm' : (k : ℝ) * P.u ≤ m := by exact_mod_cast hwm
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) ≤ m := le_trans hw0 hwm'
    exact_mod_cast this
  have hR1 : 1 ≤ R := by linarith
  set W : Sub m := WS v S with hW
  set U : Sub m := L.U R W with hU
  set Ys := Ysums P S C k with hYs
  have hYne : Ys.Nonempty := card_Ysums_pos P S C k
  -- one representation per sum
  let ρOf : IVec m → Rep m k := fun y =>
    if h : ∃ ρ ∈ Level.reps (Zset P S C) k P.u, ρ.val = y then h.choose
    else ⟨fun _ => true, fun _ => 0⟩
  have hρ : ∀ y ∈ Ys, ρOf y ∈ Level.reps (Zset P S C) k P.u ∧ (ρOf y).val = y := by
    intro y hy
    have hex : ∃ ρ ∈ Level.reps (Zset P S C) k P.u, ρ.val = y := by
      have hy' : y ∈ Ysums P S C k := hy
      unfold Ysums at hy'
      exact Finset.mem_image.mp hy'
    have : ρOf y = hex.choose := dif_pos hex
    rw [this]
    exact hex.choose_spec
  -- the record map
  let recf : IVec m → (Fin k → Bool × Option (Fin t × (Vec m ⧸ orth U))) := fun y l =>
    ((ρOf y).σ l, (pickRow P S C ((ρOf y).z l)).map
      (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2))))
  obtain ⟨G, hGY, hGne, hGc, hlog⟩ := fibre_log Ys hYne recf
  -- the catalogue
  set Fc : Finset (IVec m) := (box m m).filter fun x => normSq x ≤ m ∧ CheapWith L.Phi L.U R W x
    with hFc
  set Cat : Finset (Vec m ⧸ orth U) := Fc.image (fun x => Submodule.mkQ (orth U) (toVec x))
    with hCat
  set ν : ℝ := max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4 with hν
  have hν0 : 0 ≤ ν := by
    have hlog3 : 0 ≤ Real.log (3 * m) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    positivity
  have hcatcard : (Cat.card : ℝ) ≤ Real.exp ν := by
    have h1 := L.cheap_classes hm R hR2 hRm W
    have h2 : (Cat.card : ℝ) ≤ Real.exp (L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) :=
      h1
    refine le_trans h2 (Real.exp_le_exp.mpr ?_)
    have hlog3 : 0 ≤ Real.log (3 * m) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    have hpos : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4 := by positivity
    have : L.Cnu * ((m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) ≤
        max 0 L.Cnu * ((m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hpos
    rw [hν]
    linarith
  -- the record set
  set Rpos : Finset (Bool × Option (Fin t × (Vec m ⧸ orth U))) :=
    (Finset.univ : Finset Bool) ×ˢ
      (insert none (((Finset.univ : Finset (Fin t)) ×ˢ Cat).image some)) with hRpos
  have hRcard : (Rpos.card : ℝ) ≤ (2 * (t : ℝ) + 2) * Real.exp ν := by
    have h1 : Rpos.card ≤ 2 * (1 + t * Cat.card) := by
      rw [hRpos, Finset.card_product, Finset.card_univ, Fintype.card_bool]
      apply Nat.mul_le_mul_left
      refine le_trans (Finset.card_insert_le _ _) ?_
      have h2 : (((Finset.univ : Finset (Fin t)) ×ˢ Cat).image some).card ≤ t * Cat.card := by
        calc (((Finset.univ : Finset (Fin t)) ×ˢ Cat).image some).card
            ≤ ((Finset.univ : Finset (Fin t)) ×ˢ Cat).card := Finset.card_image_le
          _ = t * Cat.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      calc (((Finset.univ : Finset (Fin t)) ×ˢ Cat).image some).card + 1 ≤ t * Cat.card + 1 :=
            Nat.add_le_add_right h2 1
        _ = 1 + t * Cat.card := Nat.add_comm _ _
    have h3 : (Rpos.card : ℝ) ≤ 2 * (1 + t * (Cat.card : ℝ)) := by exact_mod_cast h1
    have h4 : (1 : ℝ) ≤ Real.exp ν := Real.one_le_exp hν0
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have h5 : (t : ℝ) * Cat.card ≤ t * Real.exp ν := mul_le_mul_of_nonneg_left hcatcard ht0
    nlinarith
  -- records lie in the record set
  have hmemR : ∀ y ∈ Ys, recf y ∈ Fintype.piFinset (fun _ : Fin k => Rpos) := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro l
    obtain ⟨hρmem, _⟩ := hρ y hy
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    show (pickRow P S C ((ρOf y).z l)).map
      (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2))) ∈
      insert none (((Finset.univ : Finset (Fin t)) ×ˢ Cat).image some)
    cases hp : pickRow P S C ((ρOf y).z l) with
    | none => exact Finset.mem_insert_self _ _
    | some p =>
      obtain ⟨hi, hx, _⟩ := pickRow_some hp
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p.1, Submodule.mkQ (orth U) (toVec p.2)),
        Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩)
      refine Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩
      have hxK := hC p.1 hi hx
      simp only [K, Finset.mem_filter] at hxK
      have hs := sign_of_mem_signVecs hxK.1
      rw [hFc, Finset.mem_filter]
      refine ⟨sign_mem_box hs hm1, ?_, hcheap p.1 hi p.2 hx⟩
      rw [normSq_sign hs]
  -- the image of the record map is small
  have himg : logc (Ys.image recf) ≤ k * (Real.log (2 * t + 2) + ν) := by
    have hsub : Ys.image recf ⊆ Fintype.piFinset (fun _ : Fin k => Rpos) := by
      intro r hr
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hr
      exact hmemR y hy
    have hc1 : (Ys.image recf).card ≤ Rpos.card ^ k := by
      have := Finset.card_le_card hsub
      rw [Fintype.card_piFinset] at this
      simpa using this
    have hpos : (0 : ℝ) < (2 * (t : ℝ) + 2) * Real.exp ν := by positivity
    have hc2 : ((Ys.image recf).card : ℝ) ≤ ((2 * (t : ℝ) + 2) * Real.exp ν) ^ k := by
      have h1 : ((Ys.image recf).card : ℝ) ≤ (Rpos.card : ℝ) ^ k := by exact_mod_cast hc1
      refine le_trans h1 ?_
      first
        | exact pow_le_pow_left₀ (Nat.cast_nonneg _) hRcard k
        | exact pow_le_pow_left (Nat.cast_nonneg _) hRcard k
    have hone : (1 : ℝ) ≤ ((2 * (t : ℝ) + 2) * Real.exp ν) ^ k := by
      apply one_le_pow₀
      have h4 : (1 : ℝ) ≤ Real.exp ν := Real.one_le_exp hν0
      have : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      nlinarith
    have := logc_le_of_card_le hc2 hone
    rw [Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos ν).ne', Real.log_exp] at this
    exact this
  -- the fibre: differences lie in `W ⊓ orth U`
  have hGdiff : ∀ y ∈ G, ∀ y' ∈ G, toVec y - toVec y' ∈ W ⊓ orth U := by
    intro y hy y' hy'
    have hyY := hGY hy
    have hyY' := hGY hy'
    obtain ⟨hρm, hρv⟩ := hρ y hyY
    obtain ⟨hρm', hρv'⟩ := hρ y' hyY'
    have hrec : recf y = recf y' := hGc y hy y' hy'
    have hσ : ∀ l, (ρOf y').σ l = (ρOf y).σ l := by
      intro l
      have := congrFun hrec l
      have h1 : (ρOf y).σ l = (ρOf y').σ l := congrArg Prod.fst this
      exact h1.symm
    have hopt : ∀ l, (pickRow P S C ((ρOf y).z l)).map
        (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2))) =
        (pickRow P S C ((ρOf y').z l)).map
        (fun p => (p.1, Submodule.mkQ (orth U) (toVec p.2))) := by
      intro l
      have := congrFun hrec l
      exact congrArg Prod.snd this
    have hy1 : toVec y - toVec y' =
        ∑ l, ((sg ((ρOf y).σ l) : ℤ) : ℚ) • (toVec ((ρOf y).z l) - toVec ((ρOf y').z l)) := by
      have e1 : toVec y = toVec (ρOf y).val := by rw [hρv]
      have e2 : toVec y' = toVec (ρOf y').val := by rw [hρv']
      rw [e1, e2]
      unfold Rep.val
      rw [toVec_sum, toVec_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [toVec_smul, toVec_smul, hσ l, smul_sub]
    rw [hy1]
    refine Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ ?_)
    exact z_diff_mem P S v C hC U _ _ (rep_z_mem hρm l) (rep_z_mem hρm' l) (hopt l)
  -- the fibre is small
  have hGcard : logc G ≤ c1 * (((k : ℝ) * P.u) / R ^ 2) * Real.log (3 * m * R ^ 2 / ((k : ℝ) * P.u)) := by
    have hinj : Set.InjOn (fun y => Submodule.mkQ U (toVec y)) (G : Set (IVec m)) := by
      intro y hy y' hy' e
      have h1 : toVec y - toVec y' ∈ U := (Submodule.Quotient.eq U).mp e
      have h2 := (Submodule.mem_inf.mp (hGdiff y hy y' hy')).2
      have h3 := inter_orth_zero h1 h2
      funext i
      have h4 := congrFun (sub_eq_zero.mp h3) i
      have h5 : ((y i : ℤ) : ℚ) = ((y' i : ℤ) : ℚ) := h4
      exact_mod_cast h5
    have hcard : (G.card : ℝ) = (classesMod G U : ℝ) := by
      unfold classesMod
      rw [Finset.card_image_of_injOn hinj]
    have hsq : Real.sqrt ((k : ℝ) * P.u) ^ 2 = (k : ℝ) * P.u :=
      Real.sq_sqrt (by linarith)
    have hq := L.quot_count R hR1 W G (Real.sqrt ((k : ℝ) * P.u))
      (by rw [hsq]; exact hw0)
      (by rw [hsq]; exact hwm')
      (by
        intro y hy
        rw [hsq]
        have := normSq_le_of_mem_Ysums (hGY hy)
        exact_mod_cast this)
      (fun y hy y' hy' => (Submodule.mem_inf.mp (hGdiff y hy y' hy')).1)
    rw [hsq] at hq
    rw [logc_of_nonempty hGne, hcard]
    have hGpos : (0 : ℝ) < (classesMod G U : ℝ) := by
      rw [← hcard]; exact_mod_cast Finset.card_pos.mpr hGne
    have := Real.log_le_log hGpos hq
    rwa [Real.log_exp] at this
  -- combine
  have hfin : logc Ys ≤ k * (Real.log (2 * t + 2) + ν) +
      c1 * (((k : ℝ) * P.u) / R ^ 2) * Real.log (3 * m * R ^ 2 / ((k : ℝ) * P.u)) := by
    linarith
  rw [logc_of_nonempty hYne] at hfin
  unfold Hk
  have hw : (0 : ℝ) < (k : ℝ) * P.u := by linarith
  rw [div_le_iff₀ hw]
  have hR0 : (0 : ℝ) < R ^ 2 := by positivity
  have hident : ((Real.log (2 * t + 2) + ν) / P.u +
        c1 / R ^ 2 * Real.log (3 * m * R ^ 2 / ((k : ℝ) * P.u))) * ((k : ℝ) * P.u) =
      k * (Real.log (2 * t + 2) + ν) +
        c1 * (((k : ℝ) * P.u) / R ^ 2) * Real.log (3 * m * R ^ 2 / ((k : ℝ) * P.u)) := by
    first
      | (field_simp; ring)
      | field_simp
  rw [hident]
  exact hfin

end LocalCount.L4
