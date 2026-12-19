import LocalCount.Defs
import LocalCount.L1.Pigeonhole

/-!
# Corollary 1.6, direction (⇐) from Corollary 1.5

The prediction inequality is taken as the hypothesis `hpred` (it is the pinned statement
`prediction_of_local`); here we only do the asymptotic bookkeeping.
-/

open Filter Topology Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma log_sq_le {n : ℕ} (hn : 1 ≤ n) : (Real.log n) ^ 2 ≤ 4 * n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  have h := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hn0.le] at h
  have hl : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hsq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  nlinarith

lemma log_ratio_le {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) ^ 2 + 1) / Nscale n ≤ 12 / n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hN : 0 < Nscale n := lt_of_lt_of_le hn0 (Nscale_ge hn)
  have h1 : Real.log ((n : ℝ) ^ 2 + 1) ≤ 3 * Real.log n := by
    have : (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 3 := by nlinarith
    calc Real.log ((n : ℝ) ^ 2 + 1) ≤ Real.log ((n : ℝ) ^ 3) :=
          Real.log_le_log (by positivity) this
      _ = 3 * Real.log n := by rw [Real.log_pow]; norm_num
  have h2 := log_sq_le (by omega : 1 ≤ n)
  rw [div_le_div_iff₀ hN hn0]
  have e : 12 * Nscale n = 12 * (n : ℝ) ^ 2 / Real.log n := by unfold Nscale; ring
  rw [e, le_div_iff₀ hlog]
  have h3 : Real.log ((n : ℝ) ^ 2 + 1) * n * Real.log n ≤ 3 * Real.log n * n * Real.log n := by
    apply mul_le_mul_of_nonneg_right _ hlog.le
    exact mul_le_mul_of_nonneg_right h1 hn0.le
  nlinarith [mul_le_mul_of_nonneg_left h2 hn0.le]

theorem count_of_predict_aux {C : ℝ} (S : Set ℕ)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty) (b : ℕ → ℕ)
    (hb : Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0))
    (he : Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0))
    (hpred : ∀ n : ℕ, 2 ≤ n → ∀ F : Finset (SignMatrix n), F ⊆ hadamards n → F.Nonempty →
      ∀ b' : ℕ, b' < n ^ 2 →
        Real.log F.card ≤ b' * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) +
          C * (n + ((n : ℝ) ^ 2 - b') * predErr F b') / Real.log n) :
    Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  have hle : (atTop ⊓ 𝓟 S : Filter ℕ) ≤ atTop := inf_le_left
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) (atTop ⊓ 𝓟 S) (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat).mono_left hle
  have hupper : Tendsto (fun n : ℕ => (b n : ℝ) / Nscale n * Real.log 2 + 12 / n + |C| / n +
      |C| * |predErr (hadamards n) (b n)|) (atTop ⊓ 𝓟 S) (𝓝 0) := by
    have t1 := hb.mul_const (Real.log 2)
    have t2 := hinv.const_mul 12
    have t3 := hinv.const_mul |C|
    have t4 := (he.abs).const_mul |C|
    have := ((t1.add t2).add t3).add t4
    simpa [div_eq_mul_inv] using this
  have hS : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ), n ∈ S := mem_inf_of_right (mem_principal_self S)
  have h3 : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ), 3 ≤ n :=
    Filter.Eventually.filter_mono hle (eventually_ge_atTop 3)
  have hb1 : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ), (b n : ℝ) / Nscale n < 1 :=
    hb.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hS, h3] with n hn hn3
    exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr (hex n hn).card_pos))
      (Nscale_nonneg (by omega))
  · filter_upwards [hS, h3, hb1] with n hn hn3 hbn
    have hn2 : 2 ≤ n := by omega
    have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hn0 : (0 : ℝ) < n := by linarith
    have hlog1 : 1 ≤ Real.log n := by
      rw [Real.le_log_iff_exp_le hn0]
      have := Real.exp_one_lt_d9
      linarith
    have hlog : 0 < Real.log n := by linarith
    have hN : 0 < Nscale n := lt_of_lt_of_le hn0 (Nscale_ge hn2)
    have hNle : Nscale n ≤ (n : ℝ) ^ 2 := by
      unfold Nscale; exact div_le_self (sq_nonneg _) hlog1
    have hbN : (b n : ℝ) < Nscale n := by
      rwa [div_lt_one hN] at hbn
    have hbn2 : b n < n ^ 2 := by
      have : (b n : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le hbN hNle
      exact_mod_cast this
    have h := hpred n hn2 (hadamards n) (Finset.Subset.refl _) (hex n hn) (b n) hbn2
    set e := predErr (hadamards n) (b n) with he_def
    set T : ℝ := C * (n + ((n : ℝ) ^ 2 - b n) * e) / Real.log n with hT_def
    have hL := log_ratio_le hn2
    have hr0 : 0 ≤ ((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2 := by
      apply div_nonneg _ (by positivity)
      have : (b n : ℝ) < (n : ℝ) ^ 2 := lt_of_lt_of_le hbN hNle
      linarith
    have hr1 : ((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ b n := Nat.cast_nonneg _
      linarith
    have hTN : T / Nscale n = C / n + C * e * (((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2) := by
      simp only [hT_def]
      unfold Nscale
      field_simp
    have hCe : C * e * (((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2) ≤ |C| * |e| := by
      calc C * e * (((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2)
          ≤ |C * e * (((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2)| := le_abs_self _
        _ = |C| * |e| * (((n : ℝ) ^ 2 - b n) / (n : ℝ) ^ 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hr0]
        _ ≤ |C| * |e| * 1 := mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ = |C| * |e| := mul_one _
    have hC1 : C / n ≤ |C| / n := div_le_div_of_nonneg_right (le_abs_self C) hn0.le
    calc Real.log (hadamards n).card / Nscale n
        ≤ ((b n : ℝ) * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) + T) / Nscale n :=
          div_le_div_of_nonneg_right h hN.le
      _ = (b n : ℝ) / Nscale n * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) / Nscale n
            + T / Nscale n := by
          rw [add_div, add_div]; ring
      _ ≤ _ := by rw [hTN]; linarith

end L1
end LocalCount
