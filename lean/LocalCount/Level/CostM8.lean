import LocalCount.Level.CostM6

/-!
# Cost of `M8` (plan item E3d)

`decode_outside` : the values of `Y_i` outside `D` are determined by the types and `M1..M7`
(the decoding argument without the last step). Given those values, the members of `F_{I,b}` agreeing
with `Y_i` outside `D` differ by vectors of `V_{I,b} ∩ E_D`; `quot_count` at scale `R` and `fibres`
(entries bounded by `⌊√w⌋`, rank `≤ d₀` by `U_mono` and goodness) bound their number.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}
variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

/-- **Decoding outside `D`** (the decoding of one index, without `M8`). -/
theorem decode_outside_index {ω ω' : Fin c → Ω0 ν} (i : Fin c)
    (ht : T0 (ω' i) = T0 (ω i)) (hK : Kset ν D ω' = Kset ν D ω) (hZ : Zfin ω' = Zfin ω)
    (hs : gb (yseq ω') i.1 = gb (yseq ω) i.1)
    (hb : decide (bad (T0 (ω' i)) (Jset ν D i ω')) = decide (bad (T0 (ω i)) (Jset ν D i ω)))
    (h4 : msg4 bad D ω' i = msg4 bad D ω i) (h5 : msg5 bad Iof D ω' i = msg5 bad Iof D ω i)
    (h6 : msg6 bad Iof Uf D ω' i = msg6 bad Iof Uf D ω i)
    (h7 : msg7 bad Iof Uf D ρ0 ω' i = msg7 bad Iof Uf D ρ0 ω i) :
    ∀ j, j ∉ D → Y0 (ω' i) j = Y0 (ω i) j := by
  have hb' : bad (T0 (ω' i)) (Jset ν D i ω') ↔ bad (T0 (ω i)) (Jset ν D i ω) := by
    simpa using hb
  by_cases hbad : bad (T0 (ω i)) (Jset ν D i ω)
  · have hbad' : bad (T0 (ω' i)) (Jset ν D i ω') := hb'.mpr hbad
    unfold msg4 at h4
    rw [if_pos hbad', if_pos hbad] at h4
    intro j _
    exact congrFun h4 j
  · have hbad' : ¬ bad (T0 (ω' i)) (Jset ν D i ω') := fun h => hbad (hb'.mp h)
    have hUsp : Usp bad Iof Uf D ω' i = Usp bad Iof Uf D ω i := by
      unfold Usp
      rw [ht, h5, hK]
    have hU : toVec (Y0 (ω i)) - toVec (Y0 (ω' i)) ∈ Usp bad Iof Uf D ω i := by
      unfold msg6 at h6
      rw [if_neg hbad', if_neg hbad, hUsp] at h6
      have hmem : toVec (Y0 (ω' i)) ∈
          {v : Vec m | toVec (Y0 (ω' i)) - v ∈ Usp bad Iof Uf D ω i} := by
        show toVec (Y0 (ω' i)) - toVec (Y0 (ω' i)) ∈ Usp bad Iof Uf D ω i
        rw [sub_self]
        exact Submodule.zero_mem _
      rw [h6] at hmem
      exact hmem
    have hpiv : ∀ j, Pivot.IsPivot (Usp bad Iof Uf D ω i) D j →
        Y0 (ω i) j - guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) j (Y0 (ω i)) =
        Y0 (ω' i) j - guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) j (Y0 (ω' i)) := by
      intro j hj
      unfold msg7 at h7
      rw [if_neg hbad', if_neg hbad, ht, hs, hZ, hUsp] at h7
      have h9 := congrFun h7 j
      simp only [corr, hj, ↓reduceIte] at h9
      exact h9.symm
    have hdec := Pivot.decode_vec (Usp bad Iof Uf D ω i) D
      (guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω))
      (fun j y y' h => guessF_congr (T0 (ω i)) D ρ0 _ _ j y y' h) (Y0 (ω i)) (Y0 (ω' i)) hU hpiv
    intro j hjD
    exact (hdec j hjD).symm

/-- Chain form: equal types and `M_0 .. M_6` give equal values of every `Y_i` outside `D`. -/
theorem decode_outside_chain {ω ω' : Fin c → Ω0 ν}
    (h : ∀ j, j < 7 → Mseq bad Iof Uf D ρ0 ω' j = Mseq bad Iof Uf D ρ0 ω j)
    (ht : tvec ω' = tvec ω) (i : Fin c) : ∀ j, j ∉ D → Y0 (ω' i) j = Y0 (ω i) j := by
  have hZ := mseq_Z bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have hsg := mseq_signs bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have hfl := mseq_flags bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have h4 := mseq_4 bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have h5 := mseq_5 bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have h6 := mseq_6 bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  have h7 : msg7 bad Iof Uf D ρ0 ω' = msg7 bad Iof Uf D ρ0 ω := by
    simpa [Mseq] using h 6 (by norm_num)
  have hK := kset_of_prefix bad Iof Uf D ρ0 (j := 7) (by norm_num) h
  exact decode_outside_index bad Iof Uf D ρ0 i (congrFun ht i) hK hZ (congrFun hsg i)
    (congrFun hfl i) (congrFun h4 i) (congrFun h5 i) (congrFun h6 i) (congrFun h7 i)

/-! ## Counting -/

/-- `y` with the coordinates in `D` zeroed. -/
def yout (D : Finset (Fin m)) (y : IVec m) : IVec m := fun j => if j ∈ D then 0 else y j

/-- `y` restricted to `D` (zero outside). -/
def rD (D : Finset (Fin m)) (y : IVec m) : IVec m := fun j => if j ∈ D then y j else 0

/-- Members of the class agreeing with a given vector outside `D`. -/
def G8 (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m) (D : Finset (Fin m)) (yo : IVec m) :
    Finset (IVec m) :=
  (Fcl τ p).filter fun y => yout D y = yo

lemma E_mono' {J K : Finset (Fin m)} (h : J ⊆ K) : E J ≤ E K := by
  intro v hv
  rw [Proofs.mem_E_iff] at hv ⊢
  intro i hi
  exact hv i fun h' => hi (h h')

lemma natAbs_le_sqrt {y : IVec m} {s : ℝ} (hy : (normSq y : ℝ) ≤ s) (j : Fin m) :
    (y j).natAbs ≤ ⌊Real.sqrt s⌋₊ := by
  apply Nat.le_floor
  have h1 : (y j) ^ 2 ≤ normSq y :=
    Finset.single_le_sum (f := fun i => y i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : (((y j).natAbs : ℝ)) ^ 2 ≤ s := by
    have h3 : (((y j).natAbs : ℤ)) ^ 2 = (y j) ^ 2 := Int.natAbs_sq _
    have h4 : (((y j).natAbs : ℝ)) ^ 2 = ((y j : ℤ) : ℝ) ^ 2 := by
      have : (((y j).natAbs : ℤ) : ℝ) ^ 2 = ((y j : ℤ) : ℝ) ^ 2 := by exact_mod_cast h3
      simpa using this
    rw [h4]
    have : ((y j : ℤ) : ℝ) ^ 2 ≤ (normSq y : ℝ) := by exact_mod_cast h1
    linarith
  calc ((y j).natAbs : ℝ) = Real.sqrt (((y j).natAbs : ℝ) ^ 2) :=
        (Real.sqrt_sq (Nat.cast_nonneg _)).symm
    _ ≤ Real.sqrt s := Real.sqrt_le_sqrt h2

/-- **Counting the members agreeing outside `D`.** -/
theorem log_card_G8_le (L : LatticeFacts) {Rp : ℝ} (hRp : 1 ≤ Rp) (τ : TypeT Zs k u)
    (p : Finset (Fin k) × IVec m) {D J : Finset (Fin m)} (hDJ : D ⊆ J) {d₀ : ℝ}
    (hdim : (dim (L.U Rp (Vp τ p ⊓ E J)) : ℝ) ≤ d₀) (yo : IVec m) {y0 : IVec m}
    (hy0 : y0 ∈ G8 τ p D yo) (hs1 : 1 ≤ (k : ℝ) * u) (hsm : (k : ℝ) * u ≤ m) :
    Real.log ((G8 τ p D yo).card : ℝ) ≤
      c1 * (((k : ℝ) * u) / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) +
        d₀ * Real.log (3 * Real.sqrt m) := by
  set s : ℝ := (k : ℝ) * u with hs
  have hs0 : 0 < s := by linarith
  have hr : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
  set F := G8 τ p D yo with hF
  set X := L.U Rp (Vp τ p ⊓ E D) with hX
  have hnorm : ∀ y ∈ F, (normSq y : ℝ) ≤ s := fun y hy => by
    have : normSq y ≤ (k : ℤ) * u := normSq_le_of_mem_Fcl (Finset.mem_filter.mp hy).1
    rw [hs]
    exact_mod_cast this
  have hdiff : ∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ Vp τ p ⊓ E D := by
    intro y hy y' hy'
    have hy1 := Finset.mem_filter.mp hy
    have hy2 := Finset.mem_filter.mp hy'
    refine ⟨diff_mem_Vp hy1.1 hy2.1, Proofs.mem_E_iff.mpr ?_⟩
    intro j hj
    have e : yout D y j = yout D y' j := by rw [hy1.2, hy2.2]
    simp [yout, hj] at e
    simp [toVec, e]
  have hq := L.quot_count Rp hRp (Vp τ p ⊓ E D) F (Real.sqrt s)
    (by rw [hr]; exact hs1) (by rw [hr]; exact hsm) (by rw [hr]; exact hnorm) hdiff
  rw [hr] at hq
  set b : ℕ := ⌊Real.sqrt s⌋₊ with hb
  have hbox : ∀ y ∈ F, y ∈ box m b := fun y hy => mem_box (fun j => natAbs_le_sqrt (hnorm y hy) j)
  have hdimX : dim X ≤ dim (L.U Rp (Vp τ p ⊓ E J)) :=
    Proofs.dim_mono (L.U_mono Rp hRp _ _ (inf_le_inf_left _ (E_mono' hDJ)))
  have hdimR : (dim X : ℝ) ≤ d₀ := le_trans (by exact_mod_cast hdimX) hdim
  have hfib : ∀ a ∈ F.image (fun y => Submodule.mkQ X (toVec y)),
      (F.filter fun y => Submodule.mkQ X (toVec y) = a).card ≤ (2 * b + 1) ^ dim X := by
    intro a _
    refine fibres_c _ X b ?_ ?_
    · intro y hy y' hy'
      have h1 := (Finset.mem_filter.mp hy).2
      have h2 := (Finset.mem_filter.mp hy').2
      rw [← h2, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h1
      exact h1
    · intro y hy
      exact hbox y (Finset.mem_filter.mp hy).1
  have hcard := Finset.card_le_mul_card_image F ((2 * b + 1) ^ dim X) hfib
  have hcl : (classesMod F X : ℝ) ≤
      Real.exp (c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s)) := hq
  have hcl' : ((F.image fun y => Submodule.mkQ X (toVec y)).card : ℝ) ≤
      Real.exp (c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s)) := hcl
  have hFpos : 0 < F.card := Finset.card_pos.mpr ⟨y0, hy0⟩
  have hFle : (F.card : ℝ) ≤ ((2 * (b : ℝ) + 1) ^ dim X) *
      Real.exp (c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s)) := by
    have h1 : (F.card : ℝ) ≤ (((2 * b + 1) ^ dim X : ℕ) : ℝ) *
        ((F.image fun y => Submodule.mkQ X (toVec y)).card : ℝ) := by exact_mod_cast hcard
    refine h1.trans ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hcl' (by positivity)
  have hb1 : (1 : ℝ) ≤ 2 * (b : ℝ) + 1 := by
    have : (0 : ℝ) ≤ b := Nat.cast_nonneg _
    linarith
  have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hbs : (b : ℝ) ≤ Real.sqrt m := by
    calc (b : ℝ) ≤ Real.sqrt s := Nat.floor_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hsm
  have hlog2 : Real.log (2 * (b : ℝ) + 1) ≤ Real.log (3 * Real.sqrt m) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog0 : 0 ≤ Real.log (2 * (b : ℝ) + 1) := Real.log_nonneg hb1
  calc Real.log (F.card : ℝ)
      ≤ Real.log (((2 * (b : ℝ) + 1) ^ dim X) *
          Real.exp (c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s))) :=
        Real.log_le_log (by exact_mod_cast hFpos) hFle
    _ = (dim X : ℝ) * Real.log (2 * (b : ℝ) + 1) +
          c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s) := by
        rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    _ ≤ d₀ * Real.log (3 * Real.sqrt m) +
          c1 * (s / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / s) := by
        have h1 : (dim X : ℝ) * Real.log (2 * (b : ℝ) + 1) ≤ d₀ * Real.log (2 * (b : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hdimR hlog0
        have h2 : d₀ * Real.log (2 * (b : ℝ) + 1) ≤ d₀ * Real.log (3 * Real.sqrt m) :=
          mul_le_mul_of_nonneg_left hlog2 (le_trans (Nat.cast_nonneg _) hdimR)
        linarith
    _ = _ := by ring

/-! ## The message -/

def S8 {c : ℕ} (D : Finset (Fin m)) (flags : Fin c → Bool) (τs : Fin c → TypeT Zs k u)
    (ps : Fin c → Finset (Fin k) × IVec m) (y4 yos : Fin c → IVec m) (i : Fin c) :
    Finset (IVec m) :=
  if flags i = true then {rD D (y4 i)} else (G8 (τs i) (ps i) D (yos i)).image (rD D)

def inj8 {m k c : ℕ} : (Fin c → IVec m) → Msg m k c :=
  fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr x))))))

lemma inj8_injective {m k c : ℕ} : Function.Injective (inj8 (m := m) (k := k) (c := c)) := by
  intro a b h
  simpa [inj8] using h

/-- **Cost of `M8`.** `Good` supplies `hdim`; `Rp` is the paper's `R`:
`H(M8 | T, M1..M7) ≤ c (c₁ (w/Rp²) log(3 m Rp²/w) + d₀ log(3√m))`. -/
theorem cost8 (L : LatticeFacts) {Rp : ℝ} (hRp : 1 ≤ Rp) {d₀ : ℝ}
    (hdim : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (dim (L.U Rp (Vp (T0 (ω i)) (msg5 bad Iof D ω i) ⊓ E (Jset ν D i ω))) : ℝ) ≤ d₀)
    (hd0 : 0 ≤ d₀) (hs1 : 1 ≤ (k : ℝ) * u) (hsm : (k : ℝ) * u ≤ m) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 7)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 7) ≤
      c * (c1 * (((k : ℝ) * u) / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) +
        d₀ * Real.log (3 * Real.sqrt m)) := by
  have hs0 : 0 < (k : ℝ) * u := by linarith
  let yos : (Fin c → Ω0 ν) → Fin c → IVec m := fun ω i => yout D (Y0 (ω i))
  have hmem8 : ∀ (ω : Fin c → Ω0 ν) (i : Fin c),
      msg8 D ω i ∈ S8 D (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (msg4 bad D ω) (yos ω) i := by
    intro ω i
    by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
    · have hf := (flag_true_iff bad D ω i).mpr hb
      unfold S8
      rw [if_pos hf]
      have : msg4 bad D ω i = Y0 (ω i) := by simp [msg4, hb]
      rw [this, Finset.mem_singleton]
      rfl
    · have hf : ¬ msgFlags bad D ω i = true := fun h => hb ((flag_true_iff bad D ω i).mp h)
      unfold S8
      rw [if_neg hf]
      refine Finset.mem_image.mpr ⟨Y0 (ω i), ?_, rfl⟩
      unfold G8
      rw [Finset.mem_filter]
      refine ⟨?_, rfl⟩
      have e5 : msg5 bad Iof D ω i = (Iof (T0 (ω i)) (Jset ν D i ω),
          (R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω))) := by
        unfold msg5
        rw [if_neg hb]
      show Y0 (ω i) ∈ Fcl (T0 (ω i)) (msg5 bad Iof D ω i)
      rw [mem_Fcl]
      refine ⟨R0 (ω i), R0_mem (ω i), ?_, rfl⟩
      rw [e5]
  let B : (Fin c → Ω0 ν) → Finset (Msg m k c) := fun ω =>
    (Fintype.piFinset (S8 D (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (msg4 bad D ω)
      (yos ω))).image inj8
  have hmem : ∀ ω, Mseq bad Iof Uf D ρ0 ω 7 ∈ B ω := fun ω =>
    Finset.mem_image.mpr ⟨msg8 D ω, Fintype.mem_piFinset.mpr (hmem8 ω), rfl⟩
  have hinv : ∀ ω ω', pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 7 ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 7 ω → B ω' = B ω := by
    intro ω ω' h
    have hu := pre_unpack bad Iof Uf D ρ0 h
    have hf := mseq_flags bad Iof Uf D ρ0 (j := 7) (by norm_num) hu.2
    have h4 := mseq_4 bad Iof Uf D ρ0 (j := 7) (by norm_num) hu.2
    have h5 := mseq_5 bad Iof Uf D ρ0 (j := 7) (by norm_num) hu.2
    have hy : yos ω' = yos ω := by
      funext i j
      have := decode_outside_chain bad Iof Uf D ρ0 hu.2 hu.1 i j
      by_cases hj : j ∈ D
      · simp [yos, yout, hj]
      · simp [yos, yout, hj, this hj]
    show (Fintype.piFinset (S8 D (msgFlags bad D ω') (tvec ω') (msg5 bad Iof D ω')
        (msg4 bad D ω') (yos ω'))).image inj8 =
      (Fintype.piFinset (S8 D (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω)
        (msg4 bad D ω) (yos ω))).image inj8
    rw [hf, hu.1, h5, h4, hy]
  have h1 := ((P0 ν).pi c).condEnt_le_log_inv _ _ B hmem hinv
  refine h1.trans ?_
  have hX : 0 ≤ c1 * (((k : ℝ) * u) / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) +
      d₀ * Real.log (3 * Real.sqrt m) := by
    have hc1 : 0 < c1 := by unfold c1; positivity
    have hR2 : 1 ≤ Rp ^ 2 := by nlinarith
    have h1 : 0 ≤ c1 * (((k : ℝ) * u) / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) := by
      refine mul_nonneg (mul_nonneg hc1.le (by positivity)) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hs0]
      nlinarith [mul_le_mul_of_nonneg_left hR2 (by linarith : (0 : ℝ) ≤ m)]
    have hm1 : (1 : ℝ) ≤ Real.sqrt m := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith)
    have h2 : 0 ≤ d₀ * Real.log (3 * Real.sqrt m) :=
      mul_nonneg hd0 (Real.log_nonneg (by linarith))
    linarith
  have hB : ∀ ω, Real.log ((B ω).card : ℝ) ≤
      c * (c1 * (((k : ℝ) * u) / Rp ^ 2) * Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) +
        d₀ * Real.log (3 * Real.sqrt m)) := by
    intro ω
    have hcard : (B ω).card = (Fintype.piFinset (S8 D (msgFlags bad D ω) (tvec ω)
        (msg5 bad Iof D ω) (msg4 bad D ω) (yos ω))).card :=
      Finset.card_image_of_injective _ inj8_injective
    rw [hcard, log_card_piFinset _ (msg8 D ω) (hmem8 ω)]
    calc ∑ i, Real.log ((S8 D (msgFlags bad D ω) (tvec ω) (msg5 bad Iof D ω) (msg4 bad D ω)
            (yos ω) i).card : ℝ)
        ≤ ∑ _i : Fin c, (c1 * (((k : ℝ) * u) / Rp ^ 2) *
            Real.log (3 * m * Rp ^ 2 / ((k : ℝ) * u)) + d₀ * Real.log (3 * Real.sqrt m)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hf : msgFlags bad D ω i = true
          · unfold S8
            rw [if_pos hf]
            simpa using hX
          · have hb : ¬ bad (T0 (ω i)) (Jset ν D i ω) :=
              fun h => hf ((flag_true_iff bad D ω i).mpr h)
            have hmem' := hmem8 ω i
            unfold S8 at hmem' ⊢
            rw [if_neg hf] at hmem' ⊢
            have hy0 : Y0 (ω i) ∈ G8 (T0 (ω i)) (msg5 bad Iof D ω i) D (yos ω i) := by
              obtain ⟨y, hy, _⟩ := Finset.mem_image.mp hmem'
              have e5 : msg5 bad Iof D ω i = (Iof (T0 (ω i)) (Jset ν D i ω),
                  (R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω))) := by
                unfold msg5
                rw [if_neg hb]
              unfold G8
              rw [Finset.mem_filter, mem_Fcl]
              refine ⟨⟨R0 (ω i), R0_mem (ω i), ?_, rfl⟩, rfl⟩
              rw [e5]
            have hlog := log_card_G8_le L hRp (T0 (ω i)) (msg5 bad Iof D ω i)
              (D := D) (J := Jset ν D i ω) (by intro x hx; unfold Jset; exact Finset.mem_union_left _ hx)
              (hdim i ω hb) (yos ω i) hy0 hs1 hsm
            have hpos : 0 < (((G8 (T0 (ω i)) (msg5 bad Iof D ω i) D (yos ω i)).image (rD D)).card) :=
              Finset.card_pos.mpr ⟨_, hmem'⟩
            have hle : ((((G8 (T0 (ω i)) (msg5 bad Iof D ω i) D (yos ω i)).image (rD D)).card : ℕ) : ℝ)
                ≤ ((G8 (T0 (ω i)) (msg5 bad Iof D ω i) D (yos ω i)).card : ℝ) := by
              exact_mod_cast Finset.card_image_le
            exact (Real.log_le_log (by exact_mod_cast hpos) hle).trans hlog
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ _ := FinProb.expect_mono _ _ _ hB
    _ = _ := FinProb.expect_const _ _

end Experiment
end LocalCount.Level
