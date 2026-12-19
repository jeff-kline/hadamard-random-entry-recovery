import LocalCount.L4.HighPhase
import LocalCount.L4.RowsSmall

/-!
# The large-`u` range of Theorem 4.1: composition of the two phases
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma exists_dyadic (x : ℝ) (hx : 1 ≤ x) :
    ∃ J : ℕ, (2 : ℝ) ^ J ≤ x ∧ x < 2 ^ (J + 1) := by
  have hN : ⌊x⌋₊ ≠ 0 := by
    have : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    omega
  refine ⟨Nat.log 2 ⌊x⌋₊, ?_, ?_⟩
  · have h1 : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 hN
    have h2 : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h1
    have h3 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    push_cast at h2
    linarith
  · have h1 : ⌊x⌋₊ < 2 ^ (Nat.log 2 ⌊x⌋₊).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊).succ : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h3 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast at h2
    simpa [Nat.succ_eq_add_one] using lt_of_lt_of_le h3 h2

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9
  linarith

lemma rows_core (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    {D K : ℝ} (hDa : a₀ ≤ D) (hD4 : 4 ≤ D)
    (hXD : ∀ T : ℝ, D ≤ T →
      C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    (hK1 : 2 * D + 3 ≤ K)
    (hK2 : 1 + c1 * (D + 6) / 2 + 2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ≤ K)
    (P : RowProblem m t) (hm : L.m0 ≤ m) (hm2 : 2 ≤ m)
    (hl1 : 1 ≤ Real.log m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m)
    (hE : 6 * Real.log m ^ 3 ≤ P.u)
    (hden : (Real.log (2 * t + 2) +
        max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u ≤
        1 / (2 * Real.log m))
    (hfl : Real.log m ≤ (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))
    (F : Finset (Fin t → IVec m)) (hreal : ∀ A ∈ F, IsRealization P A) :
    logc F ≤ (C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) +
        8 * K * (42 + C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) + 2 * K + 1) *
      (m * P.u / Real.log m) := by
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hlogm : 0 < Real.log m := by linarith
  have hκ := kappa_pos
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hE0 : 0 ≤ (m : ℝ) * P.u / Real.log m := by positivity
  have hcoef : 0 ≤ C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) +
        8 * K * (42 + C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) + 2 * K + 1 := by
    have h1 : 0 ≤ 2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4) :=
      div_nonneg (by linarith) (mul_nonneg hκ.le (by positivity))
    have h2 : 0 ≤ C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)) := div_nonneg hC2 hκ.le
    have h3 : 0 ≤ C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) := mul_nonneg hC2 h1
    have h4 : 0 ≤ 8 * K * (42 + C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  by_cases hF : F.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hF
    subst hF
    have : logc (∅ : Finset (Fin t → IVec m)) = 0 := by simp [logc]
    rw [this]
    exact mul_nonneg hcoef hE0
  obtain ⟨A0, hA0⟩ := hF
  obtain ⟨J, hJ1, hJ2⟩ := exists_dyadic _ hl1
  have hσ0 := initState_inv P F ⟨A0, hA0⟩ hreal A0
  -- starting rate
  have hstart : ∀ i, i ∉ (initState P F A0).S →
      logc ((initState P F A0).C i) ≤ P.u * (2 * K * 2 ^ J) := by
    intro i hi
    refine le_trans (initState_rate P F A0 hum i hi) (mul_le_mul_of_nonneg_left ?_ (by linarith))
    have hm0 : (0 : ℝ) < m := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      linarith
    have hpos : 0 < 3 * Real.exp 1 * (m : ℝ) / P.u := by positivity
    have hle : 3 * Real.exp 1 * (m : ℝ) / P.u ≤ 3 * Real.exp 1 * m :=
      div_le_self (by positivity) hu1
    have h1 := Real.log_le_log hpos hle
    rw [Real.log_mul (by positivity) hm0.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
      Real.log_exp] at h1
    have h3 := log_three_le_two
    have h2J : Real.log m / 2 ≤ 2 ^ J := by
      have : Real.log m < 2 ^ (J + 1) := hJ2
      rw [pow_succ] at this
      linarith
    nlinarith
  obtain ⟨σL, hσL, hFL, hlogL, hrateL⟩ :=
    low_phase L hOL hC2 P hm2 hu9 hum hDa hD4 hXD hK1 J (initState P F A0) hσ0 hstart
  obtain ⟨σH, hσH, hFH, hlogH, hrateH⟩ :=
    high_phase L hOL hC2 P hm hm2 hu9 hum hDa hD4 hXD hK2 J hJ1 hden hfl σL hσL hrateL
  have hB0 : 0 ≤ (P.u : ℝ) * (2 * K / 2 ^ (J + 1)) := by positivity
  have hfin := logc_F_le P σH hσH _ hrateH hB0
  have hlogF : logc (initState P F A0).F = logc F := rfl
  have ht : (t : ℝ) ≤ m := by exact_mod_cast P.t_le_m
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h2J : Real.log m ≤ 2 ^ (J + 1) := hJ2.le
  have hr0 : (0 : ℝ) < 2 ^ (J + 1) := by positivity
  -- final rate bound
  have hrate : (t : ℝ) * ((P.u : ℝ) * (2 * K / 2 ^ (J + 1))) ≤ 2 * K * ((m : ℝ) * P.u / Real.log m) := by
    have h1 : 2 * K / 2 ^ (J + 1) ≤ 2 * K / Real.log m :=
      div_le_div_of_nonneg_left (by linarith) hlogm h2J
    have h2 : (P.u : ℝ) * (2 * K / 2 ^ (J + 1)) ≤ P.u * (2 * K / Real.log m) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    calc (t : ℝ) * ((P.u : ℝ) * (2 * K / 2 ^ (J + 1))) ≤ t * (P.u * (2 * K / Real.log m)) :=
          mul_le_mul_of_nonneg_left h2 ht0
      _ ≤ m * (P.u * (2 * K / Real.log m)) :=
          mul_le_mul_of_nonneg_right ht (by positivity)
      _ = 2 * K * ((m : ℝ) * P.u / Real.log m) := by ring
  -- level terms
  have hJl : (J : ℝ) ≤ Real.log m := by
    have : (J : ℝ) < 2 ^ J := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg _
  have hl2 := log_two_le_one
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlev : (J : ℝ) * (Real.log m * (t * Real.log 2)) +
      (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) ≤ (m * P.u / Real.log m) := by
    have htl : (t : ℝ) * Real.log 2 ≤ m := by nlinarith
    have htl0 : 0 ≤ (t : ℝ) * Real.log 2 := by positivity
    have h1 : (J : ℝ) * Real.log m + (J + 1) * (Real.log m + 1) ≤ 5 * Real.log m ^ 2 := by
      have ha : (J : ℝ) * Real.log m ≤ Real.log m * Real.log m :=
        mul_le_mul_of_nonneg_right hJl hlogm.le
      have hb : ((J : ℝ) + 1) * (Real.log m + 1) ≤ (Real.log m + 1) * (Real.log m + 1) :=
        mul_le_mul (by linarith) (le_refl _) (by linarith) (by linarith)
      nlinarith [ha, hb, hl1]
    have h2 : (J : ℝ) * (Real.log m * (t * Real.log 2)) +
        (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) =
        ((J : ℝ) * Real.log m + (J + 1) * (Real.log m + 1)) * (t * Real.log 2) := by ring
    rw [h2]
    have h3 : ((J : ℝ) * Real.log m + (J + 1) * (Real.log m + 1)) * (t * Real.log 2) ≤
        5 * Real.log m ^ 2 * m :=
      mul_le_mul h1 htl htl0 (by positivity)
    refine le_trans h3 ?_
    rw [le_div_iff₀ hlogm]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hh := mul_le_mul_of_nonneg_left hE hm0
    have h3 : 0 ≤ (m : ℝ) * Real.log m ^ 3 := mul_nonneg hm0 (pow_nonneg hlogm.le 3)
    nlinarith [hh, h3]
  calc logc F = logc (initState P F A0).F := hlogF.symm
    _ ≤ logc σL.F + J * (Real.log m * (t * Real.log 2)) +
        C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) * (m * P.u / Real.log m) := hlogL
    _ ≤ (logc σH.F + (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) +
        8 * K * (42 + C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) * (m * P.u / Real.log m)) +
        J * (Real.log m * (t * Real.log 2)) +
        C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) * (m * P.u / Real.log m) := by
        linarith
    _ ≤ _ := by nlinarith [hlev, hrate, hfin, hE0]

end LocalCount.L4
