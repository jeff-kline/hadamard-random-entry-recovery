import LocalCount.L4.HighStage
import LocalCount.L4.LowPhase

/-!
# The high phase: stages `r = 1, 2, ..., 2^J` with an opening each (plan §5)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma rpow_third_neg_le {D r : ℝ} (hD : 1 ≤ D) (hr : 1 ≤ r) :
    (D * r ^ 3) ^ (-((1 : ℝ) / 3)) ≤ r⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hr3 : 0 < r ^ 3 := by positivity
  have hT : r ^ 3 ≤ D * r ^ 3 := by nlinarith
  rw [Real.rpow_neg (by positivity)]
  have h1 : r ≤ (D * r ^ 3) ^ ((1 : ℝ) / 3) := by
    have h2 : (r ^ 3) ^ ((1 : ℝ) / 3) ≤ (D * r ^ 3) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow hr3.le hT (by norm_num)
    have h3 : (r ^ 3) ^ ((1 : ℝ) / 3) = r := by
      have := Real.pow_rpow_inv_natCast hr0.le (n := 3) (by norm_num)
      have e : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
      rw [e] at this
      exact this
    linarith
  exact inv_anti₀ hr0 h1

lemma log_R_le (n : ℕ) : Real.log (2 * ((2 : ℝ) ^ n) ^ 2) ≤ 2 * ((n : ℝ) + 1) := by
  have h2 := Real.log_two_lt_d9
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

lemma high_scalar {D K C₂ δ c1' x u r : ℝ} (hD : 4 ≤ D) (hr : 1 ≤ r) (hc1 : 0 ≤ c1')
    (hC : 0 ≤ C₂) (hδ : 0 < δ) (hu : 0 < u)
    (hx : x ≤ 1 / (2 * r))
    (hK : 1 + c1' * (D + 6) / 2 + 2 * C₂ / δ ≤ K) :
    2 * (x + c1' / (2 * r ^ 2) ^ 2 * (D * r ^ 3 + Real.log 3 + 2 * Real.log (2 * r ^ 2))) +
      2 * (C₂ * ((D * r ^ 3) ^ (-((1 : ℝ) / 3)) / δ)) ≤ K / r := by
  have hr0 : 0 < r := by linarith
  have hl3 := log_three_le_two
  have hlR : Real.log (2 * r ^ 2) ≤ 2 * r ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * r ^ 2 by positivity)
    linarith
  have hlR0 : 0 ≤ Real.log (2 * r ^ 2) := Real.log_nonneg (by nlinarith)
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hr2 : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ hr (by norm_num)
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr
  have hin : D * r ^ 3 + Real.log 3 + 2 * Real.log (2 * r ^ 2) ≤ (D + 6) * r ^ 3 := by
    nlinarith
  have hin0 : 0 ≤ D * r ^ 3 + Real.log 3 + 2 * Real.log (2 * r ^ 2) := by
    have : 0 ≤ D * r ^ 3 := by positivity
    linarith
  have hc1' : 0 ≤ c1' / (2 * r ^ 2) ^ 2 := by positivity
  have h2 : c1' / (2 * r ^ 2) ^ 2 * (D * r ^ 3 + Real.log 3 + 2 * Real.log (2 * r ^ 2)) ≤
      c1' / (2 * r ^ 2) ^ 2 * ((D + 6) * r ^ 3) := mul_le_mul_of_nonneg_left hin hc1'
  have h2' : c1' / (2 * r ^ 2) ^ 2 * ((D + 6) * r ^ 3) = c1' * (D + 6) / 4 / r := by
    field_simp
    ring
  have h3 : (D * r ^ 3) ^ (-((1 : ℝ) / 3)) ≤ r⁻¹ := rpow_third_neg_le (by linarith) hr
  have h3' : C₂ * ((D * r ^ 3) ^ (-((1 : ℝ) / 3)) / δ) ≤ C₂ * (r⁻¹ / δ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 hδ.le) hC
  have h3'' : C₂ * (r⁻¹ / δ) = C₂ / δ / r := by field_simp
  have h1 : x ≤ 1 / (2 * r) := hx
  have hKr : (1 + c1' * (D + 6) / 2 + 2 * C₂ / δ) / r ≤ K / r :=
    div_le_div_of_nonneg_right hK hr0.le
  have e : (1 + c1' * (D + 6) / 2 + 2 * C₂ / δ) / r =
      1 / r + c1' * (D + 6) / 2 / r + 2 * (C₂ / δ / r) := by
    field_simp
  have e1 : 2 * (1 / (2 * r)) = 1 / r := by field_simp
  have e2 : 2 * (c1' * (D + 6) / 4 / r) = c1' * (D + 6) / 2 / r := by ring
  nlinarith

lemma high_phase (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hm : L.m0 ≤ m) (hm2 : 2 ≤ m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m)
    {D K : ℝ} (hDa : a₀ ≤ D) (hD4 : 4 ≤ D)
    (hXD : ∀ T : ℝ, D ≤ T →
      C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    (hK : 1 + c1 * (D + 6) / 2 + 2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ≤ K)
    (J : ℕ) (hJ : (2 : ℝ) ^ J ≤ Real.log m)
    (hden : (Real.log (2 * t + 2) +
        max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u ≤
        1 / (2 * Real.log m))
    (hfl : Real.log m ≤ (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))
    (σ0 : St m t) (h0 : σ0.Inv P)
    (hρ0 : ∀ i, i ∉ σ0.S → logc (σ0.C i) ≤ P.u * (2 * K)) :
    ∃ σ : St m t, σ.Inv P ∧ σ.F ⊆ σ0.F ∧
      logc σ0.F ≤ logc σ.F + (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) +
        8 * K * (42 + C₂ / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) * (m * P.u / Real.log m) ∧
      ∀ i, i ∉ σ.S → logc (σ.C i) ≤ P.u * (2 * K / 2 ^ (J + 1)) := by
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hu0 : (0 : ℝ) < P.u := by linarith
  obtain ⟨κ, hκe⟩ : ∃ κ : ℝ, κ = 1 - (3 / 4 : ℝ) ^ (4 : ℝ) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκe]; exact kappa_pos
  rw [← hκe]
  obtain ⟨δ, hδe⟩ : ∃ δ : ℝ, δ = 1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3) := ⟨_, rfl⟩
  have hKδ : 1 + c1 * (D + 6) / 2 + 2 * C₂ / δ ≤ K := by rw [hδe]; exact hK
  have hD0 : 0 < D := by linarith
  have hJ1 : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ (by norm_num)
  have hl1 : (1 : ℝ) ≤ Real.log m := le_trans hJ1 hJ
  have hlogm : 0 < Real.log m := by linarith
  have hδ : 0 < δ := by
    have : (3 / 4 : ℝ) ^ ((1 : ℝ) / 3) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    rw [hδe]; linarith
  have hκ' : κ ≠ 0 := hκ.ne'
  have hlogm' : Real.log m ≠ 0 := hlogm.ne'
  have hc1 : 0 ≤ c1 := by unfold c1; positivity
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 2 * C₂ / δ := by positivity
    have : 0 ≤ c1 * (D + 6) / 2 := by positivity
    linarith
  let ρ : ℕ → ℝ := fun n => 2 * K / 2 ^ n
  let α : ℕ → ℝ := fun n =>
    2 * m * (10 * Real.log (2 * ((2 : ℝ) ^ n) ^ 2) / Real.log m +
        1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) +
      C₂ * m / Real.log m * (((D * ((2 : ℝ) ^ n) ^ 3) ^ (-(4 : ℝ))) / κ)
  let c : ℕ → ℝ := fun _ => (Real.log m + 1) * (t * Real.log 2)
  have hρ : ∀ n, 0 ≤ ρ n := fun n => by
    simp only [ρ]; positivity
  have hstage : ∀ n < J + 1, ∀ σ : St m t, σ.Inv P →
      (∀ i, i ∉ σ.S → logc (σ.C i) ≤ P.u * ρ n) →
      ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧
        logc σ.F ≤ logc σ'.F + c n + α n * (P.u * ρ n) ∧
        ∀ i, i ∉ σ'.S → logc (σ'.C i) ≤ P.u * ρ (n + 1) := by
    intro n hn σ hσ hB
    have hr1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hr0 : (0 : ℝ) < 2 ^ n := by positivity
    have hrJ : (2 : ℝ) ^ n ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) (by omega)
    have hrl : (2 : ℝ) ^ n ≤ Real.log m := le_trans hrJ hJ
    have hr3 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 3 := one_le_pow₀ hr1
    have hT : D ≤ D * ((2 : ℝ) ^ n) ^ 3 := by nlinarith
    have hBρ : 0 ≤ P.u * ρ n := mul_nonneg hu0.le (hρ n)
    have hR2 : (2 : ℝ) ≤ 2 * ((2 : ℝ) ^ n) ^ 2 := by nlinarith
    have hlog3m : Real.log m ≤ Real.log (3 * m) := by
      apply Real.log_le_log (by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith)
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      linarith
    have hRm : 2 * ((2 : ℝ) ^ n) ^ 2 ≤ 2 * Real.log (3 * m) ^ 2 := by
      have : (2 : ℝ) ^ n ≤ Real.log (3 * m) := le_trans hrl hlog3m
      nlinarith
    obtain ⟨σ', h1, h2, h4, h6⟩ :=
      high_stage L hOL hC2 P hm hm2 hu9 hum (T := D * ((2 : ℝ) ^ n) ^ 3) (le_trans hDa hT)
        (le_trans hD4 hT) (hXD _ hT) (R := 2 * ((2 : ℝ) ^ n) ^ 2) hR2 hRm σ hσ (P.u * ρ n) hBρ hB
    rw [← hκe] at h4
    rw [← hδe] at h6
    refine ⟨σ', h1, h2, ?_, ?_⟩
    · simp only [α, c]
      linarith
    · intro i hi
      refine le_trans (h6 i hi) (mul_le_mul_of_nonneg_left ?_ hu0.le)
      have hx : (Real.log (2 * t + 2) +
          max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u ≤
          1 / (2 * (2 : ℝ) ^ n) := by
        refine le_trans hden ?_
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have hs := high_scalar (D := D) (K := K) (C₂ := C₂) (δ := δ) (c1' := c1) (u := P.u)
        hD4 hr1 hc1 hC2 hδ hu0 hx hKδ
      have e : ρ (n + 1) = K / 2 ^ n := by
        simp only [ρ]
        rw [pow_succ]
        field_simp
      rw [e]
      exact hs
  obtain ⟨σN, hσN, hFN, hlog, hrate⟩ :=
    run_stages P ρ α c (J + 1) hρ hstage σ0 h0 (fun i hi => by simpa [ρ] using hρ0 i hi)
  refine ⟨σN, hσN, hFN, ?_, fun i hi => by simpa [ρ] using hrate i hi⟩
  have hsum : ∑ n ∈ range (J + 1), (c n + α n * (P.u * ρ n)) ≤
      (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) +
        8 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) := by
    rw [Finset.sum_add_distrib]
    have hc : ∑ n ∈ range (J + 1), c n = (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) := by
      simp [c]
    have hterm : ∀ n ∈ range (J + 1), α n * (P.u * ρ n) ≤
        2 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) *
          ((1 + (n : ℝ)) * (1 / 2 : ℝ) ^ n) := by
      intro n hn
      have hr1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have hr0 : (0 : ℝ) < 2 ^ n := by positivity
      have hr3 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 3 := one_le_pow₀ hr1
      have hTpos : 0 < D * ((2 : ℝ) ^ n) ^ 3 := by positivity
      have hT1 : (1 : ℝ) ≤ D * ((2 : ℝ) ^ n) ^ 3 := by nlinarith
      have hT4 : (D * ((2 : ℝ) ^ n) ^ 3) ^ (-(4 : ℝ)) ≤ 1 := by
        rw [rpow_neg_four hTpos]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ hT1)
      have hT40 : 0 ≤ (D * ((2 : ℝ) ^ n) ^ 3) ^ (-(4 : ℝ)) := Real.rpow_nonneg hTpos.le _
      have hlR := log_R_le n
      have hn1 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have hfl' : 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤ 1 / Real.log m :=
        one_div_le_one_div_of_le hlogm hfl
      have hA : α n ≤ (m / Real.log m) * ((1 + (n : ℝ)) * (42 + C₂ / κ)) := by
        simp only [α]
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        have e1 : 2 * (m : ℝ) * (10 * Real.log (2 * ((2 : ℝ) ^ n) ^ 2) / Real.log m +
            1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) ≤
            2 * (m : ℝ) * (10 * (2 * ((n : ℝ) + 1)) / Real.log m + 1 / Real.log m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 10 * Real.log (2 * ((2 : ℝ) ^ n) ^ 2) / Real.log m ≤
              10 * (2 * ((n : ℝ) + 1)) / Real.log m :=
            div_le_div_of_nonneg_right (by linarith) hlogm.le
          linarith
        have e2 : C₂ * (m : ℝ) / Real.log m *
            (((D * ((2 : ℝ) ^ n) ^ 3) ^ (-(4 : ℝ))) / κ) ≤
            C₂ * (m : ℝ) / Real.log m * (1 / κ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hT4 hκ.le
        have e3 : 2 * (m : ℝ) * (10 * (2 * ((n : ℝ) + 1)) / Real.log m + 1 / Real.log m) +
            C₂ * (m : ℝ) / Real.log m * (1 / κ) =
            (m / Real.log m) * (40 * ((n : ℝ) + 1) + 2 + C₂ / κ) := by
          field_simp
          ring
        have e4 : (m / Real.log m) * (40 * ((n : ℝ) + 1) + 2 + C₂ / κ) ≤
            (m / Real.log m) * ((1 + (n : ℝ)) * (42 + C₂ / κ)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 0 ≤ C₂ / κ := by positivity
          nlinarith
        linarith
      have hρn : P.u * ρ n = P.u * (2 * K) * (1 / 2 : ℝ) ^ n := by
        simp only [ρ]
        rw [one_div, inv_pow]
        ring
      have hpos : 0 ≤ P.u * ρ n := mul_nonneg hu0.le (hρ n)
      calc α n * (P.u * ρ n) ≤ (m / Real.log m) * ((1 + (n : ℝ)) * (42 + C₂ / κ)) *
            (P.u * ρ n) := mul_le_mul_of_nonneg_right hA hpos
        _ = 2 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) *
            ((1 + (n : ℝ)) * (1 / 2 : ℝ) ^ n) := by
          rw [hρn]; ring
    have hα : ∑ n ∈ range (J + 1), α n * (P.u * ρ n) ≤
        8 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) := by
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      have h1 := tele_sum_le (J + 1)
      have h0' : 0 ≤ 2 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) := by
        have : 0 ≤ C₂ / κ := by positivity
        have : 0 ≤ m * (P.u : ℝ) / Real.log m := by positivity
        positivity
      have := mul_le_mul_of_nonneg_left h1 h0'
      linarith
    linarith
  have hfin : ∑ n ∈ range (J + 1), (c n + α n * (P.u * ρ n)) ≤
      (J + 1) * ((Real.log m + 1) * (t * Real.log 2)) +
        8 * K * (42 + C₂ / κ) * (m * P.u / Real.log m) := hsum
  linarith

end LocalCount.L4
