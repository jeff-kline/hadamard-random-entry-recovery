import LocalCount.Defs
import LocalCount.Adaptive.Strategy
import LocalCount.Adaptive.Potential
import LocalCount.Adaptive.Size
import LocalCount.Adaptive.Extend
import LocalCount.Adaptive.Numeric

/-!
# The state of the full strategy (M3b, stage 2): invariant `Inv2`

`St2` extends `St` by the sampled sets `Pk m t`, the presented blocks `Bk m t` of layer `m`, and a
ghost cost counter `cc`.  `cntf i j m` is the number of blocks presented to layer `m` in the state
`(i, j)` (phase `i`, about to run layer `j`).  `Lay` is the per-layer invariant of Lemma 7.2(ii).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure St2 (ι : Type) extends St ι where
  Pk : ℕ → ℕ → Finset ι
  Bk : ℕ → ℕ → Finset ι
  cc : ℝ

/-- Number of blocks presented to layer `m` in state `(i, j)`. -/
def cntf (i j m : ℕ) : ℕ := if m < j then i + 1 - m else i - m

def Lmax (S : Setting ι) : ℕ := 2 * Fintype.card ι + S.H

/-- A set of words as a set of codewords. -/
def Rc (S : Setting ι) (R : Finset (ι → Bool)) : Finset (CW S) :=
  (Finset.univ : Finset (CW S)).filter (fun x => x.1 ∈ R)

/-- Root set of layer `j` in state `(i, j)`. -/
def R0 (i j : ℕ) (σ : St2 ι) : Finset (ι → Bool) := if j = i then σ.V else σ.Rt j

/-- Per-layer invariant for a started layer `m` with `c ≥ 1` blocks. -/
abbrev Lay (S : Setting ι) (m c : ℕ) (R : Finset (ι → Bool)) (Pk Bk : ℕ → Finset ι) (A1 : Finset ι)
    (V : Finset (ι → Bool)) : Prop :=
  R ⊆ S.X ∧ R.Nonempty ∧ (∀ y ∈ R, ∀ y' ∈ R, (hammingDist y y' : ℝ) ≤ S.rho m) ∧ V ⊆ R ∧
  (∑ ω ∈ valid S (Rc S R) (S.H - m) (Lmax S),
      wgt S (S.q m) (Rc S R) (S.H - m) Pk Bk c ω ≤ 1 / 2) ∧
  ∃ (s : ℕ) (x : Fin (s + 1) → CW S) (τ : Fin s → Fin (S.H - m)),
    Core S (Rc S R) Pk c x τ ∧ s ≤ 2 * A1.card + (c - 1) ∧
    stepSum (aS S) x ≤ ∑ u ∈ range (c - 1), S.rho (m + u) + 2 * (A1.card : ℝ) / S.eps m ∧
    A1 ⊆ Cov S Bk x τ ∧
    ∀ y ∈ V, (∀ t < c, ∀ c' ∈ Pk t, (x (Fin.last s)).1 c' = y c') ∧
      (hammingDist (x (Fin.last s)).1 y : ℝ) ≤ S.rho (m + c - 1)

lemma Lay.mono_V {S : Setting ι} {m c : ℕ} {R : Finset (ι → Bool)} {Pk Bk : ℕ → Finset ι}
    {A1 : Finset ι} {V V' : Finset (ι → Bool)} (h : Lay S m c R Pk Bk A1 V) (hV : V' ⊆ V) :
    Lay S m c R Pk Bk A1 V' := by
  obtain ⟨h1, h2, h3, h4, h5, s, x, τ, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, h2, h3, hV.trans h4, h5, s, x, τ, h6, h7, h8, h9, fun y hy => h10 y (hV hy)⟩

/-- The invariant beyond `Inv`, relative to a block-count function `c`. -/
structure Ext (S : Setting ι) (i : ℕ) (c : ℕ → ℕ) (σ : St2 ι) : Prop where
  cntBl : ∀ m ≤ S.jstar, σ.Bl m = (range (c m)).biUnion (σ.Bk m)
  PkQ : ∀ m ≤ S.jstar, ∀ t < c m, σ.Pk m t ⊆ σ.Qd
  Aemp : ∀ m < S.jstar, c m = 0 → σ.A (m + 1) = ∅
  size : ∀ m < S.jstar, ((σ.A (m + 1)).card : ℝ) ≤ S.eps m * S.rho m / 2
  ccb : σ.cc ≤ 2 * S.lam * ((Fintype.card ι : ℝ) - S.rho i)
  lay : ∀ m < S.jstar, 1 ≤ c m →
    Lay S m (c m) (σ.Rt m) (σ.Pk m) (σ.Bk m) (σ.A (m + 1)) σ.V

abbrev Inv2 (S : Setting ι) (i j : ℕ) (σ : St2 ι) : Prop :=
  Inv S i j σ.toSt ∧ Ext S i (cntf i j) σ

lemma Ext.congr_c {S : Setting ι} {i : ℕ} {c c' : ℕ → ℕ} {σ : St2 ι} (h : Ext S i c σ)
    (hc : ∀ m ≤ S.jstar, c m = c' m) : Ext S i c' σ where
  cntBl := fun m hm => by rw [← hc m hm]; exact h.cntBl m hm
  PkQ := fun m hm t ht => h.PkQ m hm t (by rw [hc m hm]; exact ht)
  Aemp := fun m hm h0 => h.Aemp m hm (by rw [hc m hm.le]; exact h0)
  size := h.size
  ccb := h.ccb
  lay := fun m hm h1 => by
    have e := hc m hm.le
    rw [← e] at h1 ⊢
    exact h.lay m hm h1

/-! ### Counting functions -/

lemma cntf_self (i j : ℕ) : cntf i j j = i - j := by
  unfold cntf
  rw [if_neg (lt_irrefl j)]

lemma cntf_succ_ne {i j m : ℕ} (h : m ≠ j) : cntf i (j + 1) m = cntf i j m := by
  unfold cntf
  by_cases h1 : m < j
  · rw [if_pos h1, if_pos (by omega)]
  · rw [if_neg h1, if_neg (by omega)]

lemma cntf_succ_self {i j : ℕ} (h : j ≤ i) : cntf i (j + 1) j = cntf i j j + 1 := by
  rw [cntf_self]
  unfold cntf
  rw [if_pos (by omega)]
  omega

lemma cntf_next (i m : ℕ) : cntf i (i + 1) m = cntf (i + 1) 0 m := by
  unfold cntf
  by_cases h : m < i + 1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    omega

lemma cntf_phase {i j m : ℕ} (hm : m ≤ j) : cntf i (j + 1) m = cntf (i + 1) 0 m := by
  unfold cntf
  rw [if_pos (by omega), if_neg (by omega)]

/-! ### Transitions -/

def afterA2 (i j : ℕ) (σ : St2 ι) (P : Finset ι) (a : P → Bool) : St2 ι where
  toSt := afterA i j σ.toSt P a
  Pk := Function.update σ.Pk j (Function.update (σ.Pk j) (cntf i j j) P)
  Bk := Function.update σ.Bk j (Function.update (σ.Bk j) (cntf i j j) (σ.A j \ σ.Bl j))
  cc := σ.cc

def afterB2 (j : ℕ) (σ : St2 ι) (A' : Finset ι) : St2 ι :=
  { σ with toSt := afterB j σ.toSt A' }

def afterC2 (c0 : ℝ) (σ : St2 ι) (Q : Finset ι) (a : Q → Bool) : St2 ι :=
  { σ with toSt := afterC σ.toSt Q a, cc := σ.cc + c0 }

section proj
variable {i j : ℕ} {σ : St2 ι} {P : Finset ι} {a : P → Bool}

lemma afterA2_V : (afterA2 i j σ P a).V = σ.V.filter (fun y => ∀ c : P, y c.1 = a c) := rfl
lemma afterA2_A (m : ℕ) : (afterA2 i j σ P a).A m = σ.A m := rfl
lemma afterA2_Bl (m : ℕ) :
    (afterA2 i j σ P a).Bl m = if m = j then σ.A j else σ.Bl m := rfl
lemma afterA2_Qd : (afterA2 i j σ P a).Qd = σ.Qd ∪ P := rfl
lemma afterA2_Rt (m : ℕ) :
    (afterA2 i j σ P a).Rt m = if j = i ∧ m = j then σ.V else σ.Rt m := rfl
lemma afterA2_cc : (afterA2 i j σ P a).cc = σ.cc := rfl
lemma afterA2_Pk_self :
    (afterA2 i j σ P a).Pk j = Function.update (σ.Pk j) (cntf i j j) P := by
  show Function.update σ.Pk j _ j = _
  exact Function.update_self _ _ _
lemma afterA2_Bk_self :
    (afterA2 i j σ P a).Bk j = Function.update (σ.Bk j) (cntf i j j) (σ.A j \ σ.Bl j) := by
  show Function.update σ.Bk j _ j = _
  exact Function.update_self _ _ _
lemma afterA2_Pk_ne {m : ℕ} (h : m ≠ j) : (afterA2 i j σ P a).Pk m = σ.Pk m := by
  show Function.update σ.Pk j _ m = _
  exact Function.update_of_ne h _ _
lemma afterA2_Bk_ne {m : ℕ} (h : m ≠ j) : (afterA2 i j σ P a).Bk m = σ.Bk m := by
  show Function.update σ.Bk j _ m = _
  exact Function.update_of_ne h _ _
lemma afterA2_Rt_self : (afterA2 i j σ P a).Rt j = R0 i j σ := by
  rw [afterA2_Rt]
  unfold R0
  by_cases h : j = i
  · rw [if_pos ⟨h, rfl⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

variable {A' : Finset ι}
lemma afterB2_V : (afterB2 j σ A').V = σ.V := rfl
lemma afterB2_Bl (m : ℕ) : (afterB2 j σ A').Bl m = σ.Bl m := rfl
lemma afterB2_Qd : (afterB2 j σ A').Qd = σ.Qd := rfl
lemma afterB2_Rt (m : ℕ) : (afterB2 j σ A').Rt m = σ.Rt m := rfl
lemma afterB2_Pk (m : ℕ) : (afterB2 j σ A').Pk m = σ.Pk m := rfl
lemma afterB2_Bk (m : ℕ) : (afterB2 j σ A').Bk m = σ.Bk m := rfl
lemma afterB2_cc : (afterB2 j σ A').cc = σ.cc := rfl
lemma afterB2_A (m : ℕ) :
    (afterB2 j σ A').A m = if m = j + 1 then A' else σ.A m := rfl

variable {Q : Finset ι} {b : Q → Bool} {c0 : ℝ}
lemma afterC2_V : (afterC2 c0 σ Q b).V = σ.V.filter (fun y => ∀ c : Q, y c.1 = b c) := rfl
lemma afterC2_Bl (m : ℕ) : (afterC2 c0 σ Q b).Bl m = σ.Bl m := rfl
lemma afterC2_A (m : ℕ) : (afterC2 c0 σ Q b).A m = σ.A m := rfl
lemma afterC2_Qd : (afterC2 c0 σ Q b).Qd = σ.Qd ∪ Q := rfl
lemma afterC2_Rt (m : ℕ) : (afterC2 c0 σ Q b).Rt m = σ.Rt m := rfl
lemma afterC2_Pk (m : ℕ) : (afterC2 c0 σ Q b).Pk m = σ.Pk m := rfl
lemma afterC2_Bk (m : ℕ) : (afterC2 c0 σ Q b).Bk m = σ.Bk m := rfl
lemma afterC2_cc : (afterC2 c0 σ Q b).cc = σ.cc + c0 := rfl
end proj

/-! ### The cost potential -/

def ch (S : Setting ι) (σ : St2 ι) : ℝ :=
  ∑ m ∈ range (S.jstar + 1), S.q m * ((σ.Bl m).card : ℝ) + σ.cc

def Mt (S : Setting ι) : ℝ := 578 * S.lam * (Fintype.card ι : ℝ)

lemma ch_afterA (S : Setting ι) {i j : ℕ} (hj : j ≤ S.jstar) {σ : St2 ι}
    (hBA : σ.Bl j ⊆ σ.A j) (P : Finset ι) (a : P → Bool) :
    ch S (afterA2 i j σ P a) = ch S σ + S.q j * ((σ.A j \ σ.Bl j).card : ℝ) := by
  have hmem : j ∈ range (S.jstar + 1) := Finset.mem_range.mpr (by omega)
  have hcard : ((σ.A j).card : ℝ) = ((σ.A j \ σ.Bl j).card : ℝ) + ((σ.Bl j).card : ℝ) := by
    have hd : Disjoint (σ.A j \ σ.Bl j) (σ.Bl j) := Finset.sdiff_disjoint
    have h := Finset.card_union_of_disjoint hd
    rw [Finset.sdiff_union_of_subset hBA] at h
    exact_mod_cast h
  have hrest : ∑ m ∈ (range (S.jstar + 1)).erase j,
        S.q m * (((afterA2 i j σ P a).Bl m).card : ℝ)
      = ∑ m ∈ (range (S.jstar + 1)).erase j, S.q m * ((σ.Bl m).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hne : m ≠ j := (Finset.mem_erase.mp hm).1
    rw [afterA2_Bl, if_neg hne]
  have hj1 : ((afterA2 i j σ P a).Bl j) = σ.A j := by rw [afterA2_Bl, if_pos rfl]
  have e1 : S.q j * (((afterA2 i j σ P a).Bl j).card : ℝ)
      + ∑ m ∈ (range (S.jstar + 1)).erase j, S.q m * (((afterA2 i j σ P a).Bl m).card : ℝ)
      = ∑ m ∈ range (S.jstar + 1), S.q m * (((afterA2 i j σ P a).Bl m).card : ℝ) :=
    Finset.add_sum_erase (range (S.jstar + 1))
      (fun m => S.q m * (((afterA2 i j σ P a).Bl m).card : ℝ)) hmem
  have e2 : S.q j * ((σ.Bl j).card : ℝ)
      + ∑ m ∈ (range (S.jstar + 1)).erase j, S.q m * ((σ.Bl m).card : ℝ)
      = ∑ m ∈ range (S.jstar + 1), S.q m * ((σ.Bl m).card : ℝ) :=
    Finset.add_sum_erase (range (S.jstar + 1)) (fun m => S.q m * ((σ.Bl m).card : ℝ)) hmem
  unfold ch
  rw [← e1, ← e2, hrest, hj1, afterA2_cc, hcard]
  ring

lemma ch_afterB (S : Setting ι) (j : ℕ) (σ : St2 ι) (A' : Finset ι) :
    ch S (afterB2 j σ A') = ch S σ := rfl

lemma ch_afterC (S : Setting ι) (c0 : ℝ) (σ : St2 ι) (Q : Finset ι) (b : Q → Bool) :
    ch S (afterC2 c0 σ Q b) = ch S σ + c0 := by
  unfold ch
  rw [afterC2_cc]
  have : ∑ m ∈ range (S.jstar + 1), S.q m * (((afterC2 c0 σ Q b).Bl m).card : ℝ)
      = ∑ m ∈ range (S.jstar + 1), S.q m * ((σ.Bl m).card : ℝ) := rfl
  rw [this]
  ring

lemma ch_le (S : Setting ι) (hS : Aux S) {i j : ℕ} {σ : St2 ι} (hI : Inv2 S i j σ) :
    ch S σ ≤ Mt S := by
  have hlam := S.lam_pos
  have hl0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hsum := sum_q_bound S hS (fun m => ((σ.Bl m).card : ℝ)) (fun m => Nat.cast_nonneg _)
    (by
      have h1 := Finset.card_le_card (hI.1.blA 0)
      rw [hI.1.A0] at h1
      simp only [Finset.card_univ] at h1
      exact_mod_cast h1)
    (by
      intro m hm1 hm2
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have h1 := Finset.card_le_card (hI.1.blA (k + 1))
      have h2 := hI.2.size k (by omega)
      simp only [Nat.add_sub_cancel]
      have h3 : (((σ.Bl (k + 1)).card : ℕ) : ℝ) ≤ (((σ.A (k + 1)).card : ℕ) : ℝ) := by
        exact_mod_cast h1
      linarith) S.jstar le_rfl
  have hsum' : ∑ m ∈ range (S.jstar + 1), S.q m * ((σ.Bl m).card : ℝ)
      ≤ 512 * S.lam * (Fintype.card ι : ℝ)
        + 64 * S.lam * ((Fintype.card ι : ℝ) - S.rho S.jstar) := hsum
  have hρ := rho_nonneg S S.jstar
  have hcc := hI.2.ccb
  have hρi := rho_nonneg S i
  unfold ch Mt
  nlinarith [mul_nonneg hlam.le hρ, mul_nonneg hlam.le hρi, mul_nonneg hlam.le hl0]

/-! ### The initial state -/

def initSt2 (S : Setting ι) : St2 ι where
  toSt := initSt S
  Pk := fun _ _ => ∅
  Bk := fun _ _ => ∅
  cc := 0

lemma initSt2_inv (S : Setting ι) : Inv2 S 0 0 (initSt2 S) := by
  refine ⟨initSt_inv S, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _
    ext c
    simp [initSt2, initSt]
  · intro m _ t ht
    simp [cntf] at ht
  · intro m _ _
    simp [initSt2, initSt]
  · intro m _
    have h : (initSt2 S).A (m + 1) = ∅ := by simp [initSt2, initSt]
    rw [h, Finset.card_empty, Nat.cast_zero]
    exact div_nonneg (mul_nonneg (S.eps_nonneg m) (rho_nonneg S m)) (by norm_num)
  · simp [initSt2, Setting.rho]
  · intro m _ h
    simp [cntf] at h

lemma ch_init (S : Setting ι) : ch S (initSt2 S) = 0 := by
  unfold ch
  simp [initSt2, initSt]

end LocalCount.Adaptive
