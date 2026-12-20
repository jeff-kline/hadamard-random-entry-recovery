import LocalCount.Defs
import LocalCount.L1.Recovery
import LocalCount.Adaptive.Defs

/-!
# Lemma 7.1, finite form: the averaging step (M2a) and the algebraic consequence (M2c)
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

lemma card_disjoint_powersetCard {ι : Type*} [DecidableEq ι] (B U : Finset ι) (hU : U ⊆ B) (k : ℕ) :
    ((powersetCard k B).filter (fun P => Disjoint P U)).card = (B.card - U.card).choose k := by
  have h : (powersetCard k B).filter (fun P => Disjoint P U) = powersetCard k (B \ U) := by
    ext P
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  rw [h, card_powersetCard, card_sdiff_of_subset hU]

/-- M2a.  Averaging step of Lemma 7.1: some `k`-subset `P` of `B`, `k = ⌈q |B|⌉`, does not increase
the total weight, where the witness `ω` is kept (with the factor `exp (q |U ω|)`) iff `P` misses `U ω`. -/
theorem averaging {ι κ : Type*} [DecidableEq ι] (B : Finset ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (W : Finset κ) (w : κ → ℝ) (hw : ∀ ω ∈ W, 0 ≤ w ω) (U : κ → Finset ι)
    (hU : ∀ ω ∈ W, U ω ⊆ B) :
    ∃ P : Finset ι, P ⊆ B ∧ P.card = ⌈q * (B.card : ℝ)⌉₊ ∧
      ∑ ω ∈ W, (if Disjoint P (U ω) then w ω * Real.exp (q * ((U ω).card : ℝ)) else 0)
        ≤ ∑ ω ∈ W, w ω := by
  have hkb : ⌈q * (B.card : ℝ)⌉₊ ≤ B.card := by
    apply Nat.ceil_le.mpr
    have : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
    nlinarith
  have hkq : q * (B.card : ℝ) ≤ (⌈q * (B.card : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  by_cases hb0 : B.card = 0
  · have hB : B = ∅ := Finset.card_eq_zero.mp hb0
    refine ⟨∅, empty_subset _, ?_, ?_⟩
    · simp [hb0]
    · apply le_of_eq
      apply Finset.sum_congr rfl
      intro ω hω
      have h1 := hU ω hω
      rw [hB] at h1
      have : U ω = ∅ := subset_empty.mp h1
      simp [this]
  · have hbpos : 0 < B.card := Nat.pos_of_ne_zero hb0
    set k := ⌈q * (B.card : ℝ)⌉₊ with hk
    set S := powersetCard k B with hS
    have hScard : S.card = B.card.choose k := by rw [hS, card_powersetCard]
    have hSne : S.Nonempty := by
      apply Finset.card_pos.mp
      rw [hScard]
      exact Nat.choose_pos hkb
    have hsum : ∑ P ∈ S, (∑ ω ∈ W, (if Disjoint P (U ω) then w ω * Real.exp (q * ((U ω).card : ℝ))
          else 0)) ≤ ∑ P ∈ S, (∑ ω ∈ W, w ω) := by
      rw [Finset.sum_comm]
      refine le_trans (Finset.sum_le_sum (g := fun ω => (B.card.choose k : ℝ) * w ω) ?_) ?_
      swap
      · rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hScard]
      intro ω hω
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        hS, card_disjoint_powersetCard B (U ω) (hU ω hω) k]
      have hud : (U ω).card ≤ B.card := Finset.card_le_card (hU ω hω)
      have hcb := L1.choose_bound hbpos hud hkq
      have hwω := hw ω hω
      have hexp := Real.exp_pos (q * ((U ω).card : ℝ))
      have hneg : Real.exp (-(q * ((U ω).card : ℝ))) * Real.exp (q * ((U ω).card : ℝ)) = 1 := by
        rw [← Real.exp_add]; simp
      calc (((B.card - (U ω).card).choose k : ℕ) : ℝ) * (w ω * Real.exp (q * ((U ω).card : ℝ)))
          ≤ (Real.exp (-(q * ((U ω).card : ℝ))) * (B.card.choose k : ℝ))
              * (w ω * Real.exp (q * ((U ω).card : ℝ))) :=
            mul_le_mul_of_nonneg_right hcb (by positivity)
        _ = (B.card.choose k : ℝ) * w ω := by
            have : (Real.exp (-(q * ((U ω).card : ℝ))) * (B.card.choose k : ℝ))
                * (w ω * Real.exp (q * ((U ω).card : ℝ)))
                = (Real.exp (-(q * ((U ω).card : ℝ))) * Real.exp (q * ((U ω).card : ℝ)))
                  * ((B.card.choose k : ℝ) * w ω) := by ring
            rw [this, hneg, one_mul]
    have hex : ∃ P ∈ S, (∑ ω ∈ W, (if Disjoint P (U ω) then w ω * Real.exp (q * ((U ω).card : ℝ))
          else 0)) ≤ ∑ ω ∈ W, w ω := by
      by_contra hcon
      push_neg at hcon
      have := Finset.sum_lt_sum_of_nonempty hSne hcon
      linarith
    obtain ⟨P, hPS, hP⟩ := hex
    rw [hS, mem_powersetCard] at hPS
    exact ⟨P, hPS.1, hPS.2, hP⟩

/-- M2c.  Algebraic consequence of Lemma 7.1: along a branch whose weights are
`w t = w (t-1) * exp (q * u t)` and stay `≤ 1/2`, with `w 0 = r⁻¹ 2^{-T} exp (-2 λ D)`, we get
`q Σ_{t ≤ t0} u t ≤ 2 λ D + T log 2 + log r`. -/
theorem walk_log_bound {r q lam D : ℝ} {T t0 : ℕ} (hr : 0 < r) (u w : ℕ → ℝ)
    (hw0 : w 0 = r⁻¹ * (1 / 2 : ℝ) ^ T * Real.exp (-(2 * lam * D)))
    (hstep : ∀ t, t < t0 → w (t + 1) = w t * Real.exp (q * u (t + 1)))
    (hfin : w t0 ≤ 1 / 2) :
    q * ∑ t ∈ range t0, u (t + 1) ≤ 2 * lam * D + T * Real.log 2 + Real.log r := by
  have hform : ∀ m, m ≤ t0 → w m = w 0 * Real.exp (q * ∑ t ∈ range m, u (t + 1)) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [hstep m (by omega), ih (by omega), Finset.sum_range_succ, mul_add, Real.exp_add]
      ring
  have h1 := hform t0 le_rfl
  have hw0pos : 0 < w 0 := by rw [hw0]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < w 0 * Real.exp (q * ∑ t ∈ range t0, u (t + 1)) := by positivity
  rw [← h1] at hpos
  have hl := Real.log_le_log hpos hfin
  rw [h1, Real.log_mul hw0pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  have hl0 : Real.log (w 0) = -Real.log r - T * Real.log 2 - 2 * lam * D := by
    rw [hw0, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_pow, Real.log_exp, one_div, Real.log_inv]
    ring
  have hl2 : Real.log (1 / 2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [hl0, hl2] at hl
  linarith

end LocalCount.Adaptive
