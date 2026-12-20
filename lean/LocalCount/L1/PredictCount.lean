import LocalCount.Defs
import LocalCount.L1.Chain
import LocalCount.L1.Pigeonhole

/-!
# Corollary 1.6 (⇒): asymptotic bookkeeping on top of the chain rule
-/

open Filter Topology Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma errMass_nonneg {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (c : Cell n) :
    0 ≤ errMass F M c := by
  unfold errMass
  apply Finset.sum_nonneg
  intro X _
  positivity

lemma predErr_nonneg {n : ℕ} (F : Finset (SignMatrix n)) {j : ℕ} (hj : j < n ^ 2) :
    0 ≤ predErr F j := by
  unfold predErr
  apply div_nonneg
  · exact Finset.sum_nonneg (fun M _ => Finset.sum_nonneg (fun c _ => errMass_nonneg F M c))
  · have : (j : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hj
    have : (0 : ℝ) ≤ (n : ℝ) ^ 2 - j := by linarith
    positivity

/-- One order: the existence of a good `b`. -/
lemma good_b {n : ℕ} (hn : 3 ≤ n) (hne : (hadamards n).Nonempty) {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1)
    (hL : Real.log ((hadamards n).card : ℝ) ≤ r ^ 2 * Nscale n) :
    ∃ j : ℕ, j < n ^ 2 ∧ (j : ℝ) ≤ r * Nscale n + 1 ∧ 0 ≤ predErr (hadamards n) j ∧
      predErr (hadamards n) j ≤ r / Real.log 2 := by
  have hn2 : 2 ≤ n := by omega
  have hn3' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9
    linarith
  have hlog : 0 < Real.log n := by linarith
  have hN : 0 < Nscale n := lt_of_lt_of_le hn0 (Nscale_ge hn2)
  have hNle : Nscale n ≤ (n : ℝ) ^ 2 := by
    unfold Nscale; exact div_le_self (sq_nonneg _) hlog1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrN : 0 < r * Nscale n := mul_pos hr hN
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈r * Nscale n⌉₊ := ⟨_, rfl⟩
  have hBpos : 0 < B := by rw [hB]; exact Nat.ceil_pos.mpr hrN
  have hBge : r * Nscale n ≤ (B : ℝ) := by rw [hB]; exact Nat.le_ceil _
  have hBlt : (B : ℝ) < r * Nscale n + 1 := by rw [hB]; exact Nat.ceil_lt_add_one hrN.le
  have hBle : B ≤ n ^ 2 := by
    rw [hB]
    apply Nat.ceil_le.mpr
    push_cast
    calc r * Nscale n ≤ 1 * Nscale n := mul_le_mul_of_nonneg_right hr1 hN.le
      _ ≤ (n : ℝ) ^ 2 := by linarith
  obtain ⟨j, hjB, hj⟩ := exists_small_err (hadamards n) hne hBpos hBle
  refine ⟨j, lt_of_lt_of_le hjB hBle, ?_, predErr_nonneg _ (lt_of_lt_of_le hjB hBle), ?_⟩
  · have : (j : ℝ) < B := by exact_mod_cast hjB
    linarith
  · refine le_trans hj ?_
    have hBr : (0 : ℝ) < B := by exact_mod_cast hBpos
    rw [div_le_div_iff₀ (mul_pos hBr hl2) hl2]
    have h1 : Real.log ((hadamards n).card : ℝ) ≤ r * B := by
      calc Real.log ((hadamards n).card : ℝ) ≤ r ^ 2 * Nscale n := hL
        _ = r * (r * Nscale n) := by ring
        _ ≤ r * B := mul_le_mul_of_nonneg_left hBge hr.le
    nlinarith

theorem predict_of_count_aux (S : Set ℕ)
    (hex : ∀ n ∈ S, (hadamards n).Nonempty)
    (hcount : Tendsto (fun n => Real.log (hadamards n).card / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0)) :
    ∃ b : ℕ → ℕ, Tendsto (fun n => (b n : ℝ) / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) ∧
      Tendsto (fun n => predErr (hadamards n) (b n)) (atTop ⊓ 𝓟 S) (𝓝 0) := by
  have hle : (atTop ⊓ 𝓟 S : Filter ℕ) ≤ atTop := inf_le_left
  -- ε and r
  have hinvlog : Tendsto (fun n : ℕ => 1 / Real.log n) (atTop ⊓ 𝓟 S) (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h2 := (tendsto_inv_atTop_zero.comp h1).mono_left hle
    simpa [Function.comp_def, one_div] using h2
  have hε : Tendsto (fun n : ℕ => max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n))
      (atTop ⊓ 𝓟 S) (𝓝 0) := by
    have := hcount.max hinvlog
    simpa using this
  have hr : Tendsto (fun n : ℕ =>
      Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)))
      (atTop ⊓ 𝓟 S) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hε
    simpa [Function.comp_def] using this
  have hS : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ), n ∈ S := mem_inf_of_right (mem_principal_self S)
  have h3 : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ), 3 ≤ n :=
    Filter.Eventually.filter_mono hle (eventually_ge_atTop 3)
  have hr1 : ∀ᶠ n in (atTop ⊓ 𝓟 S : Filter ℕ),
      Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)) < 1 :=
    hr.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  -- the choice of b
  have hch : ∀ n : ℕ, ∃ j : ℕ, (n ∈ S ∧ 3 ≤ n ∧
      Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)) < 1) →
      (j < n ^ 2 ∧ (j : ℝ) ≤ Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
          (1 / Real.log n)) * Nscale n + 1 ∧ 0 ≤ predErr (hadamards n) j ∧
        predErr (hadamards n) j ≤ Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
          (1 / Real.log n)) / Real.log 2) := by
    intro n
    by_cases h : n ∈ S ∧ 3 ≤ n ∧
      Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)) < 1
    · obtain ⟨hnS, hn3, hr1'⟩ := h
      have hn0 : (0 : ℝ) < n := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have hlogpos : 0 < Real.log n := Real.log_pos (by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith)
      have hN : 0 < Nscale n := lt_of_lt_of_le hn0 (Nscale_ge (by omega))
      have hεpos : 0 < max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n) :=
        lt_of_lt_of_le (div_pos one_pos hlogpos) (le_max_right _ _)
      have hrpos : 0 < Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
          (1 / Real.log n)) := Real.sqrt_pos.mpr hεpos
      have hL : Real.log (hadamards n).card ≤
          (Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n))) ^ 2 *
            Nscale n := by
        rw [Real.sq_sqrt hεpos.le]
        have := le_max_left (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)
        rw [div_le_iff₀ hN] at this
        exact this
      obtain ⟨j, hj⟩ := good_b hn3 (hex n hnS) hrpos hr1'.le hL
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hch
  refine ⟨b, ?_, ?_⟩
  · -- b / N
    have hNinv : Tendsto (fun n : ℕ => 1 / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) :=
      (Tendsto.div_atTop tendsto_const_nhds Nscale_tendsto).mono_left hle
    have hup := hr.add hNinv
    have hup' : Tendsto (fun n : ℕ => Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
        (1 / Real.log n)) + 1 / Nscale n) (atTop ⊓ 𝓟 S) (𝓝 0) := by simpa using hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup' ?_ ?_
    · filter_upwards [h3] with n hn3
      have hn0 : (0 : ℝ) < n := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      exact div_nonneg (Nat.cast_nonneg _) (lt_of_lt_of_le hn0 (Nscale_ge (by omega))).le
    · filter_upwards [hS, h3, hr1] with n hnS hn3 hr1'
      have hn0 : (0 : ℝ) < n := by
        have : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith
      have hN : 0 < Nscale n := lt_of_lt_of_le hn0 (Nscale_ge (by omega))
      obtain ⟨-, hj1, -, -⟩ := hb n ⟨hnS, hn3, hr1'⟩
      rw [div_le_iff₀ hN]
      have : (Real.sqrt (max (Real.log (hadamards n).card / Nscale n) (1 / Real.log n)) +
          1 / Nscale n) * Nscale n = Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
          (1 / Real.log n)) * Nscale n + 1 := by
        field_simp
      rw [this]
      exact hj1
  · have hup : Tendsto (fun n : ℕ => Real.sqrt (max (Real.log (hadamards n).card / Nscale n)
        (1 / Real.log n)) / Real.log 2) (atTop ⊓ 𝓟 S) (𝓝 0) := by
      simpa using hr.div_const (Real.log 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hS, h3, hr1] with n hnS hn3 hr1'
      exact (hb n ⟨hnS, hn3, hr1'⟩).2.2.1
    · filter_upwards [hS, h3, hr1] with n hnS hn3 hr1'
      exact (hb n ⟨hnS, hn3, hr1'⟩).2.2.2

end L1
end LocalCount
