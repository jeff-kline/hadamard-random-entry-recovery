import LocalCount.L4.Stage

/-!
# The level phase of a stage (plan §4)

Run the levels in reverse order from the lists of the state, with threshold `T`, until the stopping
index `s`; the output rate satisfies `H₁ ≤ 2 H_{k_s} + 1`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma le_of_one_le_aOf {m k u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (h : 1 ≤ aOf m k u) :
    k * u ≤ m := by
  unfold aOf at h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hw : (0 : ℝ) < (k : ℝ) * u := by positivity
  by_cases hm0 : (m : ℝ) = 0
  · rw [hm0] at h
    simp at h
    linarith
  · have hm' : (0 : ℝ) < m := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hm0)
    have hpos : 0 < Real.exp 1 * (m : ℝ) / (k * u) := by positivity
    rw [Real.le_log_iff_exp_le hpos, le_div_iff₀ hw] at h
    have h2 : (k : ℝ) * u ≤ m := by
      have := Real.exp_pos 1
      nlinarith
    exact_mod_cast h2

lemma log_three_aOf {m k u : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hu : 1 ≤ u) :
    Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u)) = Real.log 3 + aOf m k u := by
  unfold aOf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hw : (0 : ℝ) < (k : ℝ) * u := by positivity
  have : 3 * Real.exp 1 * (m : ℝ) / ((k : ℝ) * u) = 3 * (Real.exp 1 * m / (k * u)) := by
    field_simp
  rw [this, Real.log_mul (by norm_num) (by positivity)]

lemma aOf_one_le {m u : ℕ} (hm : 1 ≤ m) (hu : 1 ≤ u) : aOf m 1 u ≤ 1 + Real.log m := by
  unfold aOf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < Real.exp 1 * (m : ℝ) / (((1 : ℕ) : ℝ) * u) := by positivity
  have hle : Real.exp 1 * (m : ℝ) / (((1 : ℕ) : ℝ) * u) ≤ Real.exp 1 * m := by
    rw [Nat.cast_one, one_mul]
    exact div_le_self (by positivity) hu1
  have := Real.log_le_log hpos hle
  rw [Real.log_mul (Real.exp_pos 1).ne' hm'.ne', Real.log_exp] at this
  exact this

lemma neg_third : (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) := by ring

lemma sum_reflect_mul (s : ℕ) (f : ℕ → ℝ) (c : ℝ) :
    ∑ j ∈ range s, c * f (s - 1 - j) = c * ∑ j ∈ range s, f j := by
  rw [← Finset.mul_sum, Finset.sum_range_reflect f s]

lemma levels_core (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hm2 : 2 ≤ m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m) {T : ℝ} (hT : a₀ ≤ T) (hT4 : 4 ≤ T)
    (hX : C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    (σ : St m t) (hσ : σ.Inv P) (S0 : Finset (Fin t)) (hS0 : S0 ⊆ σ.S)
    (Cf : Fin t → Finset (IVec m)) (B : ℝ) (hB0 : 0 ≤ B)
    (hfro : ∀ A ∈ σ.F, ∀ j, j ∉ S0 → A j ∈ Cf j)
    (hBf : ∀ j, j ∉ S0 → logc (Cf j) ≤ B) :
    ∃ (s : ℕ) (σ' : St m t), σ'.Inv P ∧ σ'.F ⊆ σ.F ∧ σ.S ⊆ σ'.S ∧
      logc σ.F ≤ logc σ'.F + Real.log m * (t * Real.log 2) + ((σ'.S \ σ.S).card : ℝ) * B ∧
      ((σ'.S \ σ.S).card : ℝ) ≤
        C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) ∧
      1 ≤ kseq m P.u s ∧ 1 ≤ aOf m (kseq m P.u s) P.u ∧ aOf m (kseq m P.u s) P.u < T ∧
      Hk P σ'.S σ'.C 1 ≤ 2 * Hk P σ.S σ.C (kseq m P.u s) +
        2 * (C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)))) := by
  have hu1 : 1 ≤ P.u := P.one_le_u
  have hm1 : 1 ≤ m := by omega
  have hlm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  obtain ⟨s, hsT, hsl, hk1s, ha1s⟩ := exists_sched hu1 hum hT4
  have hk1 : ∀ i < s, 1 ≤ kseq m P.u i := by
    intro i hi
    exact (kseq_prop hu1 hum hT4 i (fun j hj => hsT j (lt_trans hj hi))).1
  -- the number of levels
  have hs_le : (s : ℝ) ≤ Real.log m := by
    have h := (kseq_prop hu1 hum hT4 s hsT).2.2
    have h2 := aOf_one_le hm1 hu1
    linarith
  obtain ⟨σ', hσ', hF', hS', hlog', hcard', hH'⟩ :=
    chain_levels L hOL hC2 P hu9 hT hT4 s hsT hk1 σ hσ S0 hS0 Cf B hB0 hfro hBf s le_rfl
  have hsub : s - s = 0 := Nat.sub_self s
  rw [hsub, kseq_zero] at hH'
  -- the scalar sums
  set a : ℕ → ℝ := fun i => aOf m (kseq m P.u i) P.u with ha
  have hstep : ∀ i, i + 1 < s → a (i + 1) ≤ 3 / 4 * a i := by
    intro i hi
    exact a_succ_le hu1 hum hT4 (fun j hj => hsT j (by omega)) (hsT i (by omega))
  have hTpos : 0 < T := by linarith
  have h4 := sum_rpow_neg_le (p := 4) (by norm_num) hTpos s a hsT hstep
  have h13 := sum_rpow_neg_le (p := (1 : ℝ) / 3) (by norm_num) hTpos s a hsT hstep
  have hq4 : 0 < 1 - (3 / 4 : ℝ) ^ (4 : ℝ) := by
    have : (3 / 4 : ℝ) ^ (4 : ℝ) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  -- anchors
  have hanch : ((σ'.S \ σ.S).card : ℝ) ≤
      C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) := by
    refine le_trans hcard' ?_
    have e : ∑ j ∈ range s, C₂ * m * aOf m (kseq m P.u (s - 1 - j)) P.u ^ (-(4 : ℝ)) / Real.log m =
        C₂ * m / Real.log m * ∑ j ∈ range s, a (s - 1 - j) ^ (-(4 : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [ha]
      ring
    have hr : ∑ j ∈ range s, a (s - 1 - j) ^ (-(4 : ℝ)) = ∑ j ∈ range s, a j ^ (-(4 : ℝ)) :=
      Finset.sum_range_reflect (fun i => a i ^ (-(4 : ℝ))) s
    rw [e, hr]
    apply mul_le_mul_of_nonneg_left h4
    positivity
  -- the loss
  set x : ℕ → ℝ := fun j => C₂ * aOf m (kseq m P.u (s - 1 - j)) P.u ^ (-(1 : ℝ) / 3) with hx
  have hanonneg : ∀ j, 0 ≤ aOf m (kseq m P.u (s - 1 - j)) P.u := by
    intro j
    by_cases hj : j < s
    · have := hsT (s - 1 - j) (by omega)
      linarith
    · have h0 : s - 1 - j = 0 := by omega
      rw [h0, kseq_zero]
      have := one_le_aOf (m := m) (k := 1) (u := P.u) le_rfl hu1 (by simpa using hum)
      linarith
  have hxnn : ∀ j, 0 ≤ x j := by
    intro j
    exact mul_nonneg hC2 (Real.rpow_nonneg (hanonneg j) _)
  have hXb : ∑ j ∈ range s, x j ≤
      C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) := by
    have e : ∑ j ∈ range s, x j = C₂ * ∑ i ∈ range s, a i ^ (-((1 : ℝ) / 3)) := by
      simp only [hx, neg_third]
      exact sum_reflect_mul s (fun i => a i ^ (-((1 : ℝ) / 3))) C₂
    rw [e]
    exact mul_le_mul_of_nonneg_left h13 hC2
  have hXsum : ∑ j ∈ range s, x j ≤ 1 / 2 := le_trans hXb hX
  have hP := prod_one_add_le_two x hxnn s hXsum
  have hP0 : 0 ≤ ∏ j ∈ range s, (1 + x j) :=
    Finset.prod_nonneg (fun j _ => by linarith [hxnn j])
  have hH'' : 1 + Hk P σ'.S σ'.C 1 ≤
      (∏ j ∈ range s, (1 + x j)) * (1 + Hk P σ.S σ.C (kseq m P.u s)) := hH'
  have hX0 : 0 ≤ ∑ j ∈ range s, x j := Finset.sum_nonneg (fun j _ => hxnn j)
  have hfs := final_scalar (Hk_nonneg P σ.S σ.C (kseq m P.u s)) hX0 hXsum hP hP0 hH''
  have hHfin : Hk P σ'.S σ'.C 1 ≤ 2 * Hk P σ.S σ.C (kseq m P.u s) +
      2 * (C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)))) := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨s, σ', hσ', hF', hS', ?_, hanch, hk1s, ha1s, hsl, hHfin⟩
  have h1 : (s : ℝ) * ((t : ℝ) * Real.log 2) ≤ Real.log m * ((t : ℝ) * Real.log 2) :=
    mul_le_mul_of_nonneg_right hs_le (by positivity)
  linarith

end LocalCount.L4
