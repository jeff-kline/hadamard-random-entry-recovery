import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.L1.AllTargets
import LocalCount.L1.Recovery

/-!
# Sampling models 2 and 3 of Theorem 1.1 (conditional on Theorem 1.2) -- helper lemmas
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma agree_card_eq {n : ℕ} (H Y : SignMatrix n) :
    (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card + hdist H Y = n ^ 2 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cell n)))
    (fun p => H p.1 p.2 = Y p.1 p.2)
  have h2 : (univ : Finset (Cell n)).card = n ^ 2 := by simp [sq]
  have h1' : (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card
      + (univ.filter fun p : Cell n => H p.1 p.2 ≠ Y p.1 p.2).card
      = (univ : Finset (Cell n)).card := by
    first | exact h1 | simpa only [ne_eq] using h1 | convert h1 using 3
  unfold hdist
  omega

lemma hdist_le_sq {n : ℕ} (H Y : SignMatrix n) : hdist H Y ≤ n ^ 2 := by
  have := agree_card_eq H Y
  omega

/-- The tail bound `((N-d)/N)^s ≤ e^{-qd}` when `s ≥ qN`. -/
lemma ratio_pow_bound {N d s : ℕ} (hN : 0 < N) (hd : d ≤ N) {q : ℝ} (hq : q * N ≤ s) :
    (((N - d : ℕ) : ℝ) / N) ^ s ≤ Real.exp (-(q * d)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h3 : ((N - d : ℕ) : ℝ) / N ≤ Real.exp (-((d : ℝ) / N)) := by
    rw [Nat.cast_sub hd]
    have := Real.one_sub_le_exp_neg ((d : ℝ) / N)
    calc ((N : ℝ) - d) / N = 1 - (d : ℝ) / N := by field_simp
      _ ≤ _ := this
  calc (((N - d : ℕ) : ℝ) / N) ^ s ≤ (Real.exp (-((d : ℝ) / N))) ^ s :=
        pow_le_pow_left₀ (by positivity) h3 s
    _ = Real.exp (s * (-((d : ℝ) / N))) := (Real.exp_natCast_mul s _).symm
    _ ≤ Real.exp (-(q * d)) := by
        apply Real.exp_le_exp.mpr
        have : q * d ≤ s * ((d : ℝ) / N) := by
          calc q * d = (q * N) * ((d : ℝ) / N) := by field_simp
            _ ≤ s * ((d : ℝ) / N) := mul_le_mul_of_nonneg_right hq (by positivity)
        linarith

/-- Summing a bound `c Y ≤ e^{-q d(H,Y)} K` over the other Hadamard matrices. -/
theorem exp_sum_bound {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n) {H : SignMatrix n}
    (hH : IsHadamard H) {q : ℝ} (hq : 2 * C / Real.log n ≤ q) {K : ℝ} (hK : 0 ≤ K)
    (c : SignMatrix n → ℝ)
    (hc : ∀ Y, Y ≠ H → IsHadamard Y → c Y ≤ Real.exp (-(q * hdist H Y)) * K) :
    ∑ Y ∈ (hadamards n).erase H, c Y ≤ (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * K := by
  unfold LocalCountBound at hC
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hC0 : 0 ≤ C := by
    have h := hC 2 le_rfl (fun _ _ => true) 2 le_rfl (by norm_num)
    have h0 := Real.log_nonneg (le_max_left (1 : ℝ)
      (localCount (fun (_ _ : Fin 2) => true) 2 : ℝ))
    have h5 := le_trans h0 h
    have hpos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
    have h6 := (le_div_iff₀ hpos).mp h5
    by_contra hneg
    push_neg at hneg
    have : C * ((2 : ℕ) : ℝ) < 0 := mul_neg_of_neg_of_pos hneg (by norm_num)
    linarith
  have hq0 : 0 ≤ q := le_trans (div_nonneg (by linarith) hlog.le) hq
  obtain ⟨T, hT⟩ : ∃ T : Finset (SignMatrix n), T = (hadamards n).erase H := ⟨_, rfl⟩
  rw [← hT]
  have hT1 : ∀ Y ∈ T, Y ≠ H ∧ IsHadamard Y := by
    intro Y hY
    rw [hT, Finset.mem_erase, mem_hadamards] at hY
    exact hY
  have hdist_mem : ∀ Y ∈ T, hdist H Y ∈ Finset.Icc n (n ^ 2) := by
    intro Y hY
    obtain ⟨hne, hYH⟩ := hT1 Y hY
    rw [Finset.mem_Icc]
    exact ⟨dist_ge_aux hH hYH hne.symm, hdist_le_sq H Y⟩
  have step1 : ∑ Y ∈ T, c Y ≤ ∑ Y ∈ T, Real.exp (-(q * hdist H Y)) * K :=
    Finset.sum_le_sum (fun Y hY => hc Y (hT1 Y hY).1 (hT1 Y hY).2)
  have step3 : ∑ Y ∈ T, Real.exp (-(q * hdist H Y)) * K
      = ∑ d ∈ Finset.Icc n (n ^ 2),
          ((T.filter fun Y => hdist H Y = d).card : ℝ) * (Real.exp (-(q * d)) * K) := by
    have h := Finset.sum_fiberwise_of_maps_to' (g := fun Y => hdist H Y) (s := T)
      (t := Finset.Icc n (n ^ 2)) hdist_mem
      (fun d : ℕ => Real.exp (-(q * d)) * K)
    refine h.symm.trans ?_
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_const, nsmul_eq_mul]
  have step4 : ∀ d ∈ Finset.Icc n (n ^ 2),
      ((T.filter fun Y => hdist H Y = d).card : ℝ) * (Real.exp (-(q * d)) * K)
      ≤ Real.exp (-(q * n / 2)) * K := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hcnt : ((T.filter fun Y => hdist H Y = d).card : ℝ)
        ≤ Real.exp (C * d / Real.log n) := by
      have hsub : (T.filter fun Y => hdist H Y = d)
          ⊆ (hadamards n).filter fun Y => hdist H Y ≤ d := by
        intro Y hY
        rw [Finset.mem_filter] at hY ⊢
        refine ⟨?_, le_of_eq hY.2⟩
        exact (mem_hadamards.mpr (hT1 Y hY.1).2)
      have h1 : (T.filter fun Y => hdist H Y = d).card ≤ localCount H d :=
        Finset.card_le_card hsub
      have h2 := hC n hn H d hd.1 hd.2
      have hpos : (0 : ℝ) < max 1 (localCount H d : ℝ) :=
        lt_of_lt_of_le one_pos (le_max_left _ _)
      calc ((T.filter fun Y => hdist H Y = d).card : ℝ) ≤ (localCount H d : ℝ) := by
            exact_mod_cast h1
        _ ≤ max 1 (localCount H d : ℝ) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (localCount H d : ℝ))) := (Real.exp_log hpos).symm
        _ ≤ Real.exp (C * d / Real.log n) := Real.exp_le_exp.mpr h2
    have hexp : Real.exp (C * d / Real.log n) * Real.exp (-(q * d))
        ≤ Real.exp (-(q * n / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have e1 : 2 * C / Real.log n * d ≤ q * d :=
        mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg d)
      have e2 : 2 * C / Real.log n * d = 2 * (C * d / Real.log n) := by ring
      have e3 : (n : ℝ) ≤ d := by exact_mod_cast hd.1
      have e4 : q * n ≤ q * d := mul_le_mul_of_nonneg_left e3 hq0
      linarith
    have h3 : ((T.filter fun Y => hdist H Y = d).card : ℝ) * Real.exp (-(q * d))
        ≤ Real.exp (C * d / Real.log n) * Real.exp (-(q * d)) :=
      mul_le_mul hcnt le_rfl (Real.exp_pos _).le (Real.exp_pos _).le
    calc ((T.filter fun Y => hdist H Y = d).card : ℝ) * (Real.exp (-(q * d)) * K)
        = (((T.filter fun Y => hdist H Y = d).card : ℝ) * Real.exp (-(q * d))) * K := by ring
      _ ≤ (Real.exp (C * d / Real.log n) * Real.exp (-(q * d))) * K :=
          mul_le_mul_of_nonneg_right h3 hK
      _ ≤ Real.exp (-(q * n / 2)) * K := mul_le_mul_of_nonneg_right hexp hK
  have hIcc : ((Finset.Icc n (n ^ 2)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (Finset.Icc n (n ^ 2)).card ≤ n ^ 2 := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc ∑ Y ∈ T, c Y ≤ ∑ Y ∈ T, Real.exp (-(q * hdist H Y)) * K := step1
    _ = ∑ d ∈ Finset.Icc n (n ^ 2),
          ((T.filter fun Y => hdist H Y = d).card : ℝ) * (Real.exp (-(q * d)) * K) := step3
    _ ≤ ∑ d ∈ Finset.Icc n (n ^ 2), Real.exp (-(q * n / 2)) * K := Finset.sum_le_sum step4
    _ = ((Finset.Icc n (n ^ 2)).card : ℝ) * (Real.exp (-(q * n / 2)) * K) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (Real.exp (-(q * n / 2)) * K) :=
        mul_le_mul_of_nonneg_right hIcc (mul_nonneg (Real.exp_pos _).le hK)
    _ = (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * K := by ring

/-- Weight (Bernoulli model) of the sets contained in the agreement set of `H` and `Y`. -/
lemma agree_weight {n : ℕ} (H Y : SignMatrix n) (q : ℝ) :
    ∑ M ∈ (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).powerset,
        q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) = (1 - q) ^ (hdist H Y) := by
  obtain ⟨Ag, hAgdef⟩ : ∃ Ag : Finset (Cell n),
      Ag = univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2 := ⟨_, rfl⟩
  rw [← hAgdef]
  have hAg : Ag.card + hdist H Y = n ^ 2 := by rw [hAgdef]; exact agree_card_eq H Y
  calc ∑ M ∈ Ag.powerset, q ^ M.card * (1 - q) ^ (n ^ 2 - M.card)
      = ∑ M ∈ Ag.powerset, (1 - q) ^ (hdist H Y) * (q ^ M.card * (1 - q) ^ (Ag.card - M.card)) := by
        apply Finset.sum_congr rfl
        intro M hM
        have hMc : M.card ≤ Ag.card := Finset.card_le_card (Finset.mem_powerset.mp hM)
        have h : n ^ 2 - M.card = hdist H Y + (Ag.card - M.card) := by omega
        rw [h, pow_add]; ring
    _ = (1 - q) ^ (hdist H Y) * ∑ M ∈ Ag.powerset, q ^ M.card * (1 - q) ^ (Ag.card - M.card) := by
        rw [← Finset.mul_sum]
    _ = (1 - q) ^ (hdist H Y) := by
        rw [Finset.sum_pow_mul_eq_add_pow]
        have : q + (1 - q) = 1 := by ring
        rw [this, one_pow, mul_one]

end L1
end LocalCount
