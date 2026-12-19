import LocalCount.L4.LowStage

/-!
# The low phase: stages `r = 2^J, ..., 2` (plan §5)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma rpow_neg_four {x : ℝ} (hx : 0 < x) : x ^ (-(4 : ℝ)) = (x ^ 4)⁻¹ := by
  rw [Real.rpow_neg hx.le]
  congr 1
  exact_mod_cast Real.rpow_natCast x 4

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  linarith

lemma kappa_pos : 0 < 1 - (3 / 4 : ℝ) ^ (4 : ℝ) := by
  have : (3 / 4 : ℝ) ^ (4 : ℝ) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith

/-- Reflected geometric sum `∑_{n<J} (1/2)^(J-n) ≤ 1`. -/
lemma sum_half_reflect (J : ℕ) :
    ∑ n ∈ range J, (1 / 2 : ℝ) ^ (J - n) ≤ 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ n ∈ range J, (1 / 2 : ℝ) ^ (J + 1 - n) =
        (1 / 2) * ∑ n ∈ range J, (1 / 2 : ℝ) ^ (J - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [Finset.mem_range] at hn
      have : J + 1 - n = (J - n) + 1 := by omega
      rw [this, pow_succ]; ring
    have h2 : (1 / 2 : ℝ) ^ (J + 1 - J) = 1 / 2 := by
      rw [show J + 1 - J = 1 by omega]; norm_num
    rw [h, h2]
    linarith

lemma low_phase (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hm2 : 2 ≤ m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m)
    {D K : ℝ} (hDa : a₀ ≤ D) (hD4 : 4 ≤ D)
    (hXD : ∀ T : ℝ, D ≤ T →
      C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    (hK : 2 * D + 3 ≤ K) (J : ℕ)
    (σ0 : St m t) (h0 : σ0.Inv P)
    (hρ0 : ∀ i, i ∉ σ0.S → logc (σ0.C i) ≤ P.u * (2 * K * 2 ^ J)) :
    ∃ σ : St m t, σ.Inv P ∧ σ.F ⊆ σ0.F ∧
      logc σ0.F ≤ logc σ.F + J * (Real.log m * (t * Real.log 2)) +
        C₂ * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) * (m * P.u / Real.log m) ∧
      ∀ i, i ∉ σ.S → logc (σ.C i) ≤ P.u * (2 * K) := by
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨κ, hκe⟩ : ∃ κ : ℝ, κ = 1 - (3 / 4 : ℝ) ^ (4 : ℝ) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκe]; exact kappa_pos
  rw [← hκe]
  have hD0 : 0 < D := by linarith
  have hlogm : 0 < Real.log m := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith
  have hκ' : κ ≠ 0 := hκ.ne'
  have hD' : D ≠ 0 := hD0.ne'
  have hlogm' : Real.log m ≠ 0 := hlogm.ne'
  let ρ : ℕ → ℝ := fun n => 2 * K * 2 ^ (J - n)
  let α : ℕ → ℝ := fun n =>
    C₂ * m / Real.log m * (((D * 2 ^ (J - n)) ^ (-(4 : ℝ))) / κ)
  let c : ℕ → ℝ := fun _ => Real.log m * (t * Real.log 2)
  have hρ : ∀ n, 0 ≤ ρ n := fun n => by
    have : (0 : ℝ) ≤ 2 ^ (J - n) := by positivity
    simp only [ρ]; positivity
  have hstage : ∀ n < J, ∀ σ : St m t, σ.Inv P →
      (∀ i, i ∉ σ.S → logc (σ.C i) ≤ P.u * ρ n) →
      ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧
        logc σ.F ≤ logc σ'.F + c n + α n * (P.u * ρ n) ∧
        ∀ i, i ∉ σ'.S → logc (σ'.C i) ≤ P.u * ρ (n + 1) := by
    intro n hn σ hσ hB
    have hr1 : (1 : ℝ) ≤ 2 ^ (J - n) := one_le_pow₀ (by norm_num)
    have hr2 : (2 : ℝ) ≤ 2 ^ (J - n) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (J - n) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hT : D ≤ D * 2 ^ (J - n) := by nlinarith
    have hBρ : 0 ≤ P.u * ρ n := mul_nonneg (by linarith) (hρ n)
    obtain ⟨σ', h1, h2, h3, h4, h5, h6⟩ :=
      low_stage L hOL hC2 P hm2 hu9 hum (T := D * 2 ^ (J - n)) (le_trans hDa hT)
        (le_trans hD4 hT) (hXD _ hT) σ hσ (P.u * ρ n) hBρ hB
    rw [← hκe] at h5
    refine ⟨σ', h1, h2, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right h5 hBρ
      simp only [α, c]
      have h7 : ((σ'.S \ σ.S).card : ℝ) * (P.u * ρ n) ≤
          C₂ * m / Real.log m * (((D * 2 ^ (J - n)) ^ (-(4 : ℝ))) / κ) * (P.u * ρ n) := by
        refine le_trans this (le_of_eq ?_)
        rfl
      linarith
    · intro i hi
      refine le_trans (h6 i hi) (mul_le_mul_of_nonneg_left ?_ (by linarith))
      have hl3 := log_three_le_two
      have hρ1 : ρ (n + 1) * 2 = K * 2 ^ (J - n) * 2 := by
        simp only [ρ]
        have : (2 : ℝ) ^ (J - n) = 2 ^ (J - (n + 1)) * 2 := by
          rw [← pow_succ]; congr 1; omega
        rw [this]; ring
      have hρ1' : ρ (n + 1) = K * 2 ^ (J - n) := by linarith
      rw [hρ1']
      nlinarith [mul_nonneg (sub_nonneg.2 hK) (le_trans zero_le_one hr1)]
  obtain ⟨σN, hσN, hFN, hlog, hrate⟩ :=
    run_stages P ρ α c J hρ hstage σ0 h0 (fun i hi => by simpa [ρ] using hρ0 i hi)
  refine ⟨σN, hσN, hFN, ?_, fun i hi => by simpa [ρ] using hrate i hi⟩
  -- bound the sum
  have hsum : ∑ n ∈ range J, (c n + α n * (P.u * ρ n)) ≤
      J * (Real.log m * (t * Real.log 2)) +
        C₂ * (2 * K / (κ * D ^ 4)) * (m * P.u / Real.log m) := by
    rw [Finset.sum_add_distrib]
    have hc : ∑ n ∈ range J, c n = J * (Real.log m * (t * Real.log 2)) := by
      simp [c]
    have hα : ∑ n ∈ range J, α n * (P.u * ρ n) ≤
        C₂ * (2 * K / (κ * D ^ 4)) * (m * P.u / Real.log m) := by
      have hterm : ∀ n ∈ range J, α n * (P.u * ρ n) ≤
          C₂ * (2 * K / (κ * D ^ 4)) * (m * P.u / Real.log m) * (1 / 2 : ℝ) ^ (J - n) := by
        intro n hn
        have hr1 : (1 : ℝ) ≤ 2 ^ (J - n) := one_le_pow₀ (by norm_num)
        have hr0 : (0 : ℝ) < 2 ^ (J - n) := by positivity
        have hDr : 0 < D * 2 ^ (J - n) := by positivity
        have hr' : (2 : ℝ) ^ (J - n) ≠ 0 := hr0.ne'
        simp only [α, ρ]
        rw [rpow_neg_four hDr, mul_pow]
        have e : C₂ * m / Real.log m * (((D ^ 4 * (2 ^ (J - n)) ^ 4)⁻¹) / κ) *
            (P.u * (2 * K * 2 ^ (J - n))) =
            C₂ * (2 * K / (κ * D ^ 4)) * (m * P.u / Real.log m) *
              (((2:ℝ) ^ (J - n)) ^ 3)⁻¹ := by
          field_simp
        rw [e]
        apply mul_le_mul_of_nonneg_left _ (by
          have : 0 ≤ m * (P.u : ℝ) / Real.log m := by positivity
          have : 0 ≤ 2 * K / (κ * D ^ 4) := by positivity
          positivity)
        have : (1 / 2 : ℝ) ^ (J - n) = ((2 : ℝ) ^ (J - n))⁻¹ := by
          rw [one_div, inv_pow]
        rw [this]
        apply inv_anti₀ hr0
        calc (2 : ℝ) ^ (J - n) = ((2:ℝ) ^ (J - n)) ^ 1 := by ring
          _ ≤ ((2:ℝ) ^ (J - n)) ^ 3 := pow_le_pow_right₀ hr1 (by norm_num)
      refine le_trans (Finset.sum_le_sum hterm) ?_
      rw [← Finset.mul_sum]
      have h1 := sum_half_reflect J
      have h0' : 0 ≤ C₂ * (2 * K / (κ * D ^ 4)) * (m * P.u / Real.log m) := by
        have : 0 ≤ m * (P.u : ℝ) / Real.log m := by positivity
        have : 0 ≤ 2 * K / (κ * D ^ 4) := by positivity
        positivity
      have := mul_le_mul_of_nonneg_left h1 h0'
      linarith
    linarith
  linarith

end LocalCount.L4
