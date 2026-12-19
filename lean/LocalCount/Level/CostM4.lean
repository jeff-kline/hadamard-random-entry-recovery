import LocalCount.Level.CostCommon

/-!
# Costs of `M4` and `M5` (plan item E3d)

`M4` sends each bad `Y_i` explicitly (`‖Y_i‖₁ ≤ ‖Y_i‖² ≤ w`), costing `log |ℓ¹-ball|` per bad index,
and the expected number of bad indices is at most `β c` (`expect_bad_le`).
`M5` sends `(I_i, b_i)` for good `i`: `2^k` choices of `I` and an `ℓ¹` ball of radius `2βw` for `b`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

/-- Integer vectors of `ℓ¹` norm at most `s`. -/
def ball (m : ℕ) (s : ℝ) : Finset (IVec m) := (box m ⌊s⌋₊).filter fun x => (l1 x : ℝ) ≤ s

lemma natAbs_le_l1 {N : ℕ} (x : Fin N → ℤ) (i : Fin N) : (x i).natAbs ≤ l1 x :=
  Finset.single_le_sum (f := fun i => (x i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma mem_ball {m : ℕ} {s : ℝ} {x : IVec m} (h : (l1 x : ℝ) ≤ s) : x ∈ ball m s := by
  unfold ball
  rw [Finset.mem_filter]
  refine ⟨?_, h⟩
  have h1 : l1 x ≤ ⌊s⌋₊ := Nat.le_floor h
  exact mem_box (fun i => (natAbs_le_l1 x i).trans h1)

lemma zero_mem_ball {m : ℕ} {s : ℝ} (hs : 0 ≤ s) : (0 : IVec m) ∈ ball m s :=
  mem_ball (by simpa [l1] using hs)

lemma log_card_ball {m : ℕ} {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    Real.log ((ball m s).card : ℝ) ≤ s * Real.log (3 * Real.exp 1 * m / s) :=
  log_card_l1_explicit (ball m s) s (fun x hx => (Finset.mem_filter.mp hx).2)
    ⟨0, zero_mem_ball hs0.le⟩ hs0 hsm

lemma Lb_nonneg {m : ℕ} {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    0 ≤ s * Real.log (3 * Real.exp 1 * m / s) := by
  apply mul_nonneg hs0.le
  apply Real.log_nonneg
  rw [le_div_iff₀ hs0]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hm : (0 : ℝ) ≤ m := by linarith
  nlinarith [mul_nonneg (sub_nonneg.2 he) hm]

lemma l1_le_normSq {m : ℕ} (x : IVec m) : (l1 x : ℤ) ≤ normSq x := by
  unfold l1 normSq
  push_cast
  apply Finset.sum_le_sum
  intro i _
  have h := Int.natAbs_sq (x i)
  rcases Nat.eq_zero_or_pos (x i).natAbs with h0 | h0
  · rw [h0]
    have : (0 : ℤ) ≤ x i ^ 2 := sq_nonneg _
    simpa using this
  · have h1 : (1 : ℤ) ≤ ((x i).natAbs : ℤ) := by exact_mod_cast h0
    nlinarith

lemma l1_add_le {N : ℕ} (x y : Fin N → ℤ) : l1 (x + y) ≤ l1 x + l1 y := by
  unfold l1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _

lemma l1_sum_le {N : ℕ} {α : Type*} (s : Finset α) (f : α → Fin N → ℤ) :
    l1 (∑ a ∈ s, f a) ≤ ∑ a ∈ s, l1 (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l1_add_le _ _).trans (Nat.add_le_add_left ih _)

lemma l1_sg_smul {N : ℕ} (b : Bool) (z : Fin N → ℤ) : l1 (sg b • z) = l1 z := by
  unfold sg
  split_ifs
  · simp
  · simp [l1]

lemma l1_part_le {m k u : ℕ} (ρ : Rep m k) (I : Finset (Fin k)) (hz : ∀ ℓ, l1 (ρ.z ℓ) ≤ u) :
    l1 (ρ.part I) ≤ I.card * u := by
  unfold Rep.part
  refine (l1_sum_le I _).trans ?_
  calc ∑ ℓ ∈ I, l1 (sg (ρ.σ ℓ) • ρ.z ℓ) = ∑ ℓ ∈ I, l1 (ρ.z ℓ) := by simp only [l1_sg_smul]
    _ ≤ ∑ _ℓ ∈ I, u := Finset.sum_le_sum fun ℓ _ => hz ℓ
    _ = I.card * u := by rw [Finset.sum_const, smul_eq_mul]

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

lemma l1_Y0_le (ω : Ω0 ν) : (l1 (Y0 ω) : ℝ) ≤ (k : ℝ) * u := by
  have h : (l1 (Y0 ω) : ℤ) ≤ (k : ℤ) * u := (l1_le_normSq _).trans (Y0_normSq_le ω)
  exact_mod_cast h

/-! ## M4 -/

/-- The per-index sets for `M4`. -/
def S4 {m c : ℕ} (flags : Fin c → Bool) (s : ℝ) (i : Fin c) : Finset (IVec m) :=
  if flags i = true then ball m s else {0}

def inj4 {m k c : ℕ} : (Fin c → IVec m) → Msg m k c :=
  fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inl x)))

lemma inj4_injective {m k c : ℕ} : Function.Injective (inj4 (m := m) (k := k) (c := c)) := by
  intro a b h
  simpa [inj4] using h

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

/-- **Cost of `M4`.** With `bad = ¬ G`, `H(M4 | T, M1..M3) ≤ β c · w log(3em/w)`. -/
theorem cost4 (G : TypeT Zs k u → Finset (Fin m) → Prop)
    (hbad : ∀ τ J, bad τ J ↔ ¬ G τ J)
    (hw0 : 0 < (k : ℝ) * u) (hwm : (k : ℝ) * u ≤ m) (β : ℝ)
    (perm : Finset (Fin m) → Prop)
    (hperm : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), perm (Jset ν D i ω))
    (hν : ∀ J, perm J → (∑ τ ∈ ν.supp, if G τ J then 0 else ν.wt τ) ≤ β) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 3)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 3) ≤
      β * c * (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u))) := by
  have hmem4 : ∀ (ω : Fin c → Ω0 ν) (i : Fin c),
      msg4 bad D ω i ∈ S4 (msgFlags bad D ω) ((k : ℝ) * u) i := by
    intro ω i
    by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
    · have hf := (flag_true_iff bad D ω i).mpr hb
      unfold S4
      rw [if_pos hf]
      have : msg4 bad D ω i = Y0 (ω i) := by simp [msg4, hb]
      rw [this]
      exact mem_ball (l1_Y0_le (ω i))
    · have hf : ¬ msgFlags bad D ω i = true := fun h => hb ((flag_true_iff bad D ω i).mp h)
      unfold S4
      rw [if_neg hf]
      have : msg4 bad D ω i = 0 := by simp [msg4, hb]
      simp [this]
  let B : (Fin c → Ω0 ν) → Finset (Msg m k c) := fun ω =>
    (Fintype.piFinset (S4 (msgFlags bad D ω) ((k : ℝ) * u))).image inj4
  have hmem : ∀ ω, Mseq bad Iof Uf D ρ0 ω 3 ∈ B ω := fun ω =>
    Finset.mem_image.mpr ⟨msg4 bad D ω, Fintype.mem_piFinset.mpr (hmem4 ω), rfl⟩
  have hinv : ∀ ω ω', pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 3 ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 3 ω → B ω' = B ω := by
    intro ω ω' h
    have h' := (pre_unpack bad Iof Uf D ρ0 h).2
    have hf := mseq_flags bad Iof Uf D ρ0 (j := 3) (by norm_num) h'
    show (Fintype.piFinset (S4 (msgFlags bad D ω') ((k : ℝ) * u))).image inj4 =
      (Fintype.piFinset (S4 (msgFlags bad D ω) ((k : ℝ) * u))).image inj4
    rw [hf]
  have h1 := ((P0 ν).pi c).condEnt_le_log_inv _ _ B hmem hinv
  refine h1.trans ?_
  have hLb := Lb_nonneg hw0 hwm
  have hB : ∀ ω, Real.log ((B ω).card : ℝ) ≤
      (∑ i : Fin c, if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1) *
        (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u))) := by
    intro ω
    have hcard : (B ω).card = (Fintype.piFinset (S4 (msgFlags bad D ω) ((k : ℝ) * u))).card :=
      Finset.card_image_of_injective _ inj4_injective
    rw [hcard, log_card_piFinset _ (msg4 bad D ω) (hmem4 ω), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hG : G (T0 (ω i)) (Jset ν D i ω)
    · have hb : ¬ bad (T0 (ω i)) (Jset ν D i ω) := fun h => ((hbad _ _).mp h) hG
      have hf : ¬ msgFlags bad D ω i = true := fun h => hb ((flag_true_iff bad D ω i).mp h)
      unfold S4
      rw [if_neg hf, if_pos hG]
      simp
    · have hb : bad (T0 (ω i)) (Jset ν D i ω) := (hbad _ _).mpr hG
      have hf := (flag_true_iff bad D ω i).mpr hb
      unfold S4
      rw [if_pos hf, if_neg hG, one_mul]
      exact log_card_ball hw0 hwm
  have hE := expect_bad_le ν D G perm β hperm hν
  calc ((P0 ν).pi c).expect (fun ω => Real.log ((B ω).card : ℝ))
      ≤ ((P0 ν).pi c).expect (fun ω =>
          (∑ i : Fin c, if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1) *
            (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u)))) :=
        FinProb.expect_mono _ _ _ hB
    _ = ((P0 ν).pi c).expect (fun ω =>
          ∑ i : Fin c, if G (T0 (ω i)) (Jset ν D i ω) then (0 : ℝ) else 1) *
            (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u))) :=
        FinProb.expect_mul_const _ _ _
    _ ≤ (β * c) * (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u))) :=
        mul_le_mul_of_nonneg_right hE hLb

/-! ## M5 -/

def S5 {m k c : ℕ} (flags : Fin c → Bool) (s : ℝ) (i : Fin c) :
    Finset (Finset (Fin k) × IVec m) :=
  if flags i = true then {(∅, 0)} else Finset.univ ×ˢ ball m s

def inj5 {m k c : ℕ} : (Fin c → Finset (Fin k) × IVec m) → Msg m k c :=
  fun x => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl x))))

lemma inj5_injective {m k c : ℕ} : Function.Injective (inj5 (m := m) (k := k) (c := c)) := by
  intro a b h
  simpa [inj5] using h

lemma log_card_S5_good {m k : ℕ} {s : ℝ} (hs0 : 0 < s) (hsm : s ≤ m) :
    Real.log (((Finset.univ : Finset (Finset (Fin k))) ×ˢ ball m s).card : ℝ) ≤
      k * Real.log 2 + s * Real.log (3 * Real.exp 1 * m / s) := by
  have hN : 0 < (ball m s).card := Finset.card_pos.mpr ⟨0, zero_mem_ball hs0.le⟩
  have e : Real.log (((Finset.univ : Finset (Finset (Fin k))) ×ˢ ball m s).card : ℝ) =
      k * Real.log 2 + Real.log ((ball m s).card : ℝ) := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast hN.ne'), Real.log_pow]
    push_cast
    ring
  rw [e]
  have := log_card_ball hs0 hsm
  linarith

/-- **Cost of `M5`.** Assume the summands of `Zs` have `ℓ¹` norm at most `u`, and that the chosen `I`
of every good index has `|I| ≤ 2βk`. Then
`H(M5 | T, M1..M4) ≤ c (k log 2 + s log(3em/s))` with `s = 2βku`. -/
theorem cost5 (G : TypeT Zs k u → Finset (Fin m) → Prop)
    (hbad : ∀ τ J, bad τ J ↔ ¬ G τ J) (β : ℝ)
    (hZ : ∀ z ∈ Zs, l1 z ≤ u)
    (hI : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), G (T0 (ω i)) (Jset ν D i ω) →
      ((Iof (T0 (ω i)) (Jset ν D i ω)).card : ℝ) ≤ 2 * β * k)
    (hs0 : 0 < 2 * β * k * u) (hsm : 2 * β * k * u ≤ m) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 4)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 4) ≤
      c * (k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) := by
  have hmem5 : ∀ (ω : Fin c → Ω0 ν) (i : Fin c),
      msg5 bad Iof D ω i ∈ S5 (msgFlags bad D ω) (2 * β * k * u) i := by
    intro ω i
    by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
    · have hf := (flag_true_iff bad D ω i).mpr hb
      unfold S5
      rw [if_pos hf]
      simp [msg5, hb]
    · have hf : ¬ msgFlags bad D ω i = true := fun h => hb ((flag_true_iff bad D ω i).mp h)
      have hG : G (T0 (ω i)) (Jset ν D i ω) := by
        by_contra hG
        exact hb ((hbad _ _).mpr hG)
      unfold S5
      rw [if_neg hf]
      have e : msg5 bad Iof D ω i = (Iof (T0 (ω i)) (Jset ν D i ω),
          (R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω))) := by
        unfold msg5
        rw [if_neg hb]
      rw [e]
      refine Finset.mem_product.mpr ⟨Finset.mem_univ _, mem_ball ?_⟩
      have hz : ∀ ℓ, l1 ((R0 (ω i)).z ℓ) ≤ u := fun ℓ =>
        hZ _ ((mem_reps_prop ((T0 (ω i)).sub (R0_mem (ω i)))).2 ℓ)
      have h1 := l1_part_le (R0 (ω i)) (Iof (T0 (ω i)) (Jset ν D i ω)) hz
      have h2 : (l1 ((R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω))) : ℝ) ≤
          ((Iof (T0 (ω i)) (Jset ν D i ω)).card : ℝ) * u := by exact_mod_cast h1
      calc _ ≤ ((Iof (T0 (ω i)) (Jset ν D i ω)).card : ℝ) * u := h2
        _ ≤ (2 * β * k) * u :=
          mul_le_mul_of_nonneg_right (hI i ω hG) (Nat.cast_nonneg _)
  let B : (Fin c → Ω0 ν) → Finset (Msg m k c) := fun ω =>
    (Fintype.piFinset (S5 (msgFlags bad D ω) (2 * β * k * u))).image inj5
  have hmem : ∀ ω, Mseq bad Iof Uf D ρ0 ω 4 ∈ B ω := fun ω =>
    Finset.mem_image.mpr ⟨msg5 bad Iof D ω, Fintype.mem_piFinset.mpr (hmem5 ω), rfl⟩
  have hinv : ∀ ω ω', pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 4 ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 4 ω → B ω' = B ω := by
    intro ω ω' h
    have h' := (pre_unpack bad Iof Uf D ρ0 h).2
    have hf := mseq_flags bad Iof Uf D ρ0 (j := 4) (by norm_num) h'
    show (Fintype.piFinset (S5 (msgFlags bad D ω') (2 * β * k * u))).image inj5 =
      (Fintype.piFinset (S5 (msgFlags bad D ω) (2 * β * k * u))).image inj5
    rw [hf]
  have h1 := ((P0 ν).pi c).condEnt_le_log_inv _ _ B hmem hinv
  refine h1.trans ?_
  have hX : 0 ≤ (k : ℝ) * Real.log 2 +
      (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u)) := by
    have := Lb_nonneg hs0 hsm
    have h2 : 0 ≤ (k : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    linarith
  have hB : ∀ ω, Real.log ((B ω).card : ℝ) ≤
      c * (k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) := by
    intro ω
    have hcard : (B ω).card = (Fintype.piFinset (S5 (msgFlags bad D ω) (2 * β * k * u))).card :=
      Finset.card_image_of_injective _ inj5_injective
    rw [hcard, log_card_piFinset _ (msg5 bad Iof D ω) (hmem5 ω)]
    calc ∑ i, Real.log ((S5 (msgFlags bad D ω) (2 * β * k * u) i).card : ℝ)
        ≤ ∑ _i : Fin c, ((k : ℝ) * Real.log 2 +
            (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hf : msgFlags bad D ω i = true
          · unfold S5
            rw [if_pos hf]
            simpa using hX
          · unfold S5
            rw [if_neg hf]
            exact log_card_S5_good hs0 hsm
      _ = c * (k * Real.log 2 +
            (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc _ ≤ _ := FinProb.expect_mono _ _ _ hB
    _ = _ := FinProb.expect_const _ _

end Experiment
end LocalCount.Level
