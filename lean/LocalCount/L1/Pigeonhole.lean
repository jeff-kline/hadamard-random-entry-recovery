import LocalCount.Defs

/-!
# Pigeonhole (Proposition 1.4) -- helper lemmas
-/

open Finset Filter Topology

noncomputable section
open Classical

namespace LocalCount
namespace L1

/-- For a fixed mask `M`, the members of `F` lying in a class of size at most `B` number at most
`2 ^ |M| * B`. -/
lemma card_small_le {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) {B : ℝ}
    (hB : 0 ≤ B) :
    ((F.filter fun X => ((cls F M X).card : ℝ) ≤ B).card : ℝ) ≤ 2 ^ M.card * B := by
  obtain ⟨G, hG⟩ : ∃ G, G = F.filter fun X => ((cls F M X).card : ℝ) ≤ B := ⟨_, rfl⟩
  rw [← hG]
  have hmem : ∀ Y, Y ∈ G ↔ Y ∈ F ∧ ((cls F M Y).card : ℝ) ≤ B := by
    intro Y
    rw [hG, Finset.mem_filter]
  let r : SignMatrix n → (M → Bool) := fun X p => X p.1.1 p.1.2
  have h1 : G.card = ∑ f : (M → Bool), (G.filter fun X => r X = f).card :=
    Finset.card_eq_sum_card_fiberwise (by intro X _; simp)
  have h2 : ∀ f : (M → Bool), ((G.filter fun X => r X = f).card : ℝ) ≤ B := by
    intro f
    by_cases he : (G.filter fun X => r X = f) = ∅
    · rw [he]; simpa using hB
    · obtain ⟨X, hX⟩ := Finset.nonempty_iff_ne_empty.mpr he
      rw [Finset.mem_filter] at hX
      have hXG := (hmem X).mp hX.1
      have hsub : (G.filter fun Y => r Y = f) ⊆ cls F M X := by
        intro Y hY
        rw [Finset.mem_filter] at hY
        have hYG := (hmem Y).mp hY.1
        unfold cls
        rw [Finset.mem_filter]
        refine ⟨hYG.1, ?_⟩
        intro p hp
        exact congrFun (hX.2.trans hY.2.symm) ⟨p, hp⟩
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hXG.2
  have hc : Fintype.card (M → Bool) = 2 ^ M.card := by simp
  calc (G.card : ℝ) = ∑ f : (M → Bool), ((G.filter fun X => r X = f).card : ℝ) := by
        rw [h1, Nat.cast_sum]
    _ ≤ ∑ f : (M → Bool), B := Finset.sum_le_sum (fun f _ => h2 f)
    _ = 2 ^ M.card * B := by
        rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
        push_cast
        ring

/-- **Proposition 1.4, main inequality.** -/
theorem pigeonhole_main {n b : ℕ} (F : Finset (SignMatrix n)) (μ : MaskLaw n b)
    {B : ℝ} (hB : 1 ≤ B) :
    smallClassMass μ F B ≤ 2 ^ b * B := by
  unfold smallClassMass
  calc ∑ M, μ.w M * ((F.filter fun X => ((cls F M X).card : ℝ) ≤ B).card : ℝ)
      ≤ ∑ M, μ.w M * (2 ^ b * B) := by
        apply Finset.sum_le_sum
        intro M _
        by_cases h : μ.w M = 0
        · simp [h]
        · apply mul_le_mul_of_nonneg_left _ (μ.nonneg M)
          calc _ ≤ (2:ℝ) ^ M.card * B := card_small_le F M (by linarith)
            _ ≤ 2 ^ b * B := by
              apply mul_le_mul_of_nonneg_right _ (by linarith)
              exact pow_le_pow_right₀ (by norm_num) (μ.support M h)
    _ = 2 ^ b * B := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

lemma Nscale_ge {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ Nscale n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hle : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  unfold Nscale
  rw [le_div_iff₀ hlog]
  calc (n : ℝ) * Real.log n ≤ n * n := mul_le_mul_of_nonneg_left hle (by linarith)
    _ = (n : ℝ) ^ 2 := by ring

lemma Nscale_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ Nscale n :=
  le_trans (Nat.cast_nonneg n) (Nscale_ge hn)

lemma Nscale_tendsto : Tendsto (fun n : ℕ => Nscale n) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  exact Filter.eventually_atTop.2 ⟨2, fun n hn => Nscale_ge hn⟩

theorem pigeonhole_large_count_aux {n b : ℕ} {c : ℝ} (hex : (hadamards n).Nonempty)
    (hcount : c * Nscale n ≤ Real.log (hadamards n).card)
    (hb : (b : ℝ) ≤ c * Nscale n / (2 * Real.log 2)) (μ : MaskLaw n b) :
    smallClassMass μ (hadamards n) 1 ≤
      Real.exp (-(c * Nscale n / 2)) * ((hadamards n).card : ℝ) := by
  have h1 := pigeonhole_main (hadamards n) μ (le_refl (1 : ℝ))
  have hcard : (0 : ℝ) < ((hadamards n).card : ℝ) := by exact_mod_cast hex.card_pos
  have hexp : Real.exp (c * Nscale n) ≤ ((hadamards n).card : ℝ) :=
    calc Real.exp (c * Nscale n) ≤ Real.exp (Real.log ((hadamards n).card : ℝ)) :=
          Real.exp_le_exp.mpr hcount
      _ = ((hadamards n).card : ℝ) := Real.exp_log hcard
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb' : (b : ℝ) * (2 * Real.log 2) ≤ c * Nscale n := (le_div_iff₀ (by positivity)).mp hb
  have hpow : (2 : ℝ) ^ b = Real.exp (b * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
  have e1 : Real.exp (-(c * Nscale n / 2)) * Real.exp (c * Nscale n)
      = Real.exp (c * Nscale n / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc smallClassMass μ (hadamards n) 1 ≤ 2 ^ b * 1 := h1
    _ = Real.exp (b * Real.log 2) := by rw [mul_one, hpow]
    _ ≤ Real.exp (c * Nscale n / 2) := Real.exp_le_exp.mpr (by nlinarith)
    _ = Real.exp (-(c * Nscale n / 2)) * Real.exp (c * Nscale n) := e1.symm
    _ ≤ Real.exp (-(c * Nscale n / 2)) * ((hadamards n).card : ℝ) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le

theorem pigeonhole_small_count_aux (b : ℕ → ℕ) (μ : ∀ n, MaskLaw n (b n)) {p : ℝ} (hp : 0 < p)
    (hb : Tendsto (fun n => (b n : ℝ) / Nscale n) atTop (𝓝 0))
    (hsucc : ∀ᶠ n in atTop,
      p * ((hadamards n).card : ℝ) ≤ smallClassMass (μ n) (hadamards n) 1) :
    Tendsto (fun n => Real.log (max 1 ((hadamards n).card : ℝ)) / Nscale n) atTop (𝓝 0) := by
  have hN := Nscale_tendsto
  have hK : Tendsto (fun n : ℕ => |Real.log p| / Nscale n) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds hN
  have hup : Tendsto (fun n : ℕ => (b n : ℝ) / Nscale n * Real.log 2 + |Real.log p| / Nscale n)
      atTop (𝓝 0) := by
    have h := (hb.mul_const (Real.log 2)).add hK
    rw [zero_mul, add_zero] at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nscale_nonneg hn)
  · filter_upwards [hsucc, eventually_ge_atTop 2] with n hs hn
    have hNpos : 0 < Nscale n := by
      have := Nscale_ge hn
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hbound : Real.log (max 1 ((hadamards n).card : ℝ)) ≤ (b n : ℝ) * Real.log 2 + |Real.log p| := by
      by_cases hex : (hadamards n).Nonempty
      · have hcard : (0 : ℝ) < ((hadamards n).card : ℝ) := by exact_mod_cast hex.card_pos
        have hone : (1 : ℝ) ≤ ((hadamards n).card : ℝ) := by exact_mod_cast hex.card_pos
        rw [max_eq_right hone]
        have h1 := pigeonhole_main (hadamards n) (μ n) (le_refl (1 : ℝ))
        have h2 : p * ((hadamards n).card : ℝ) ≤ 2 ^ (b n) := by linarith
        have h3 := Real.log_le_log (mul_pos hp hcard) h2
        rw [Real.log_mul hp.ne' hcard.ne', Real.log_pow] at h3
        have h4 := neg_abs_le (Real.log p)
        linarith
      · have h0 : (hadamards n).card = 0 := by
          rw [Finset.not_nonempty_iff_eq_empty] at hex
          rw [hex]; rfl
        rw [h0]
        simp only [Nat.cast_zero]
        rw [show max (1 : ℝ) 0 = 1 by norm_num, Real.log_one]
        exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hl2) (abs_nonneg _)
    have e : (b n : ℝ) / Nscale n * Real.log 2 + |Real.log p| / Nscale n
        = ((b n : ℝ) * Real.log 2 + |Real.log p|) / Nscale n := by ring
    rw [e]
    exact div_le_div_of_nonneg_right hbound hNpos.le

end L1
end LocalCount
