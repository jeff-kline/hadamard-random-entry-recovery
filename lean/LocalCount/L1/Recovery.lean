import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.L1.AllTargets

/-!
# Recovery (Theorem 1.1, conditional on Theorem 1.2) -- helper lemmas
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

/-- `descFactorial` comparison: `A^{\underline s} N^s ≤ A^s N^{\underline s}` for `A ≤ N`. -/
lemma desc_le {A N : ℕ} (hAN : A ≤ N) (s : ℕ) :
    A.descFactorial s * N ^ s ≤ A ^ s * N.descFactorial s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have hkey : (A - s) * N ≤ A * (N - s) := by
      by_cases hsA : s ≤ A
      · have hsN : s ≤ N := le_trans hsA hAN
        have hAN' : (A : ℤ) ≤ N := by exact_mod_cast hAN
        zify [hsA, hsN]
        nlinarith [mul_nonneg (Int.natCast_nonneg s) (sub_nonneg.mpr hAN')]
      · have h0 : A - s = 0 := by omega
        rw [h0]; simp
    calc (A - s) * A.descFactorial s * N ^ (s + 1)
        = ((A - s) * N) * (A.descFactorial s * N ^ s) := by ring
      _ ≤ (A * (N - s)) * (A ^ s * N.descFactorial s) := Nat.mul_le_mul hkey ih
      _ = A ^ (s + 1) * ((N - s) * N.descFactorial s) := by ring

lemma choose_mul_pow_le {A N : ℕ} (hAN : A ≤ N) (s : ℕ) :
    A.choose s * N ^ s ≤ A ^ s * N.choose s := by
  have h := desc_le hAN s
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  have h2 : s.factorial * (A.choose s * N ^ s) ≤ s.factorial * (A ^ s * N.choose s) := by
    calc s.factorial * (A.choose s * N ^ s) = s.factorial * A.choose s * N ^ s := by ring
      _ ≤ A ^ s * (s.factorial * N.choose s) := h
      _ = s.factorial * (A ^ s * N.choose s) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos s)

lemma choose_bound {N d s : ℕ} (hN : 0 < N) (hd : d ≤ N) {q : ℝ} (hq : q * N ≤ s) :
    (((N - d).choose s : ℕ) : ℝ) ≤ Real.exp (-(q * d)) * (N.choose s : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have h1 := choose_mul_pow_le (A := N - d) (N := N) (Nat.sub_le N d) s
  have h1' : (((N - d).choose s : ℕ) : ℝ) * (N : ℝ) ^ s
      ≤ ((N - d : ℕ) : ℝ) ^ s * (N.choose s : ℝ) := by exact_mod_cast h1
  have h2 : (((N - d).choose s : ℕ) : ℝ) ≤ (((N - d : ℕ) : ℝ) / N) ^ s * (N.choose s : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hNpos s)]
    exact h1'
  have h3 : ((N - d : ℕ) : ℝ) / N ≤ Real.exp (-((d : ℝ) / N)) := by
    rw [Nat.cast_sub hd]
    have := Real.one_sub_le_exp_neg ((d : ℝ) / N)
    calc ((N : ℝ) - d) / N = 1 - (d : ℝ) / N := by field_simp
      _ ≤ _ := this
  have h4 : (((N - d : ℕ) : ℝ) / N) ^ s ≤ Real.exp (-(q * d)) := by
    calc (((N - d : ℕ) : ℝ) / N) ^ s ≤ (Real.exp (-((d : ℝ) / N))) ^ s :=
          pow_le_pow_left₀ (by positivity) h3 s
      _ = Real.exp (s * (-((d : ℝ) / N))) := (Real.exp_natCast_mul s _).symm
      _ ≤ Real.exp (-(q * d)) := by
          apply Real.exp_le_exp.mpr
          have : q * d ≤ s * ((d : ℝ) / N) := by
            calc q * d = (q * N) * ((d : ℝ) / N) := by field_simp
              _ ≤ s * ((d : ℝ) / N) := mul_le_mul_of_nonneg_right hq (by positivity)
          linarith
  calc (((N - d).choose s : ℕ) : ℝ) ≤ (((N - d : ℕ) : ℝ) / N) ^ s * (N.choose s : ℝ) := h2
    _ ≤ Real.exp (-(q * d)) * (N.choose s : ℝ) :=
        mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)

/-- The masks of size `s` on which `Y` agrees with `H` number `choose (n² - d(H,Y)) s`. -/
lemma count_agree {n : ℕ} (H Y : SignMatrix n) (s : ℕ) :
    ((powersetCard s (univ : Finset (Cell n))).filter fun M => AgreeOn M H Y).card
      = (n ^ 2 - hdist H Y).choose s := by
  have hA : (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card = n ^ 2 - hdist H Y := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cell n)))
      (fun p => H p.1 p.2 = Y p.1 p.2)
    have h2 : (univ : Finset (Cell n)).card = n ^ 2 := by simp [sq]
    have h1' : (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card
        + (univ.filter fun p : Cell n => H p.1 p.2 ≠ Y p.1 p.2).card = (univ : Finset (Cell n)).card := by
      first | exact h1 | simpa only [ne_eq] using h1 | convert h1 using 3
    unfold hdist
    omega
  rw [← hA, ← Finset.card_powersetCard]
  congr 1
  ext M
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff, Finset.mem_univ,
    true_and, and_true, implies_true, AgreeOn]
  first | tauto | simp [and_comm]

theorem recovery_aux {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n) {H : SignMatrix n}
    (hH : IsHadamard H) {q : ℝ} (hq : 2 * C / Real.log n ≤ q) (s : ℕ)
    (hs : q * (n : ℝ) ^ 2 ≤ s) :
    ((badMasks H s).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ) := by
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
  have hn2pos : 0 < n ^ 2 := pow_pos (by omega) 2
  have hq' : q * ((n ^ 2 : ℕ) : ℝ) ≤ s := by push_cast; exact hs
  obtain ⟨T, hT⟩ : ∃ T : Finset (SignMatrix n), T = (hadamards n).erase H := ⟨_, rfl⟩
  have hT1 : ∀ Y ∈ T, Y ≠ H ∧ IsHadamard Y := by
    intro Y hY
    rw [hT, Finset.mem_erase, mem_hadamards] at hY
    exact hY
  have hdist_mem : ∀ Y ∈ T, hdist H Y ∈ Finset.Icc n (n ^ 2) := by
    intro Y hY
    obtain ⟨hne, hYH⟩ := hT1 Y hY
    rw [Finset.mem_Icc]
    refine ⟨dist_ge_aux hH hYH hne.symm, ?_⟩
    unfold hdist
    calc _ ≤ (univ : Finset (Cell n)).card := Finset.card_filter_le _ _
      _ = n ^ 2 := by simp [sq]
  have step1 : (badMasks H s).card ≤ ∑ Y ∈ T, (n ^ 2 - hdist H Y).choose s := by
    calc (badMasks H s).card
        ≤ (T.biUnion fun Y => (powersetCard s (univ : Finset (Cell n))).filter
            fun M => AgreeOn M H Y).card := by
          apply Finset.card_le_card
          intro M hM
          unfold badMasks at hM
          rw [Finset.mem_filter] at hM
          obtain ⟨hMs, Y, hY, hYH, hag⟩ := hM
          rw [Finset.mem_biUnion]
          refine ⟨Y, ?_, Finset.mem_filter.mpr ⟨hMs, hag⟩⟩
          rw [hT, Finset.mem_erase]
          exact ⟨hYH, hY⟩
      _ ≤ ∑ Y ∈ T, ((powersetCard s (univ : Finset (Cell n))).filter
            fun M => AgreeOn M H Y).card := Finset.card_biUnion_le
      _ = ∑ Y ∈ T, (n ^ 2 - hdist H Y).choose s :=
          Finset.sum_congr rfl (fun Y _ => count_agree H Y s)
  have step2 : ∀ Y ∈ T, (((n ^ 2 - hdist H Y).choose s : ℕ) : ℝ)
      ≤ Real.exp (-(q * hdist H Y)) * (Nat.choose (n ^ 2) s : ℝ) := by
    intro Y hY
    exact choose_bound hn2pos (Finset.mem_Icc.mp (hdist_mem Y hY)).2 hq'
  have step3 : ∑ Y ∈ T, Real.exp (-(q * hdist H Y)) * (Nat.choose (n ^ 2) s : ℝ)
      = ∑ d ∈ Finset.Icc n (n ^ 2),
          ((T.filter fun Y => hdist H Y = d).card : ℝ)
            * (Real.exp (-(q * d)) * (Nat.choose (n ^ 2) s : ℝ)) := by
    have h := Finset.sum_fiberwise_of_maps_to' (g := fun Y => hdist H Y) (s := T)
      (t := Finset.Icc n (n ^ 2)) hdist_mem
      (fun d : ℕ => Real.exp (-(q * d)) * (Nat.choose (n ^ 2) s : ℝ))
    refine h.symm.trans ?_
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_const, nsmul_eq_mul]
  have hK : (0 : ℝ) ≤ (Nat.choose (n ^ 2) s : ℝ) := Nat.cast_nonneg _
  have step4 : ∀ d ∈ Finset.Icc n (n ^ 2),
      ((T.filter fun Y => hdist H Y = d).card : ℝ)
        * (Real.exp (-(q * d)) * (Nat.choose (n ^ 2) s : ℝ))
      ≤ Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ) := by
    intro d hd
    rw [Finset.mem_Icc] at hd
    have hcnt : ((T.filter fun Y => hdist H Y = d).card : ℝ) ≤ Real.exp (C * d / Real.log n) := by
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
    calc ((T.filter fun Y => hdist H Y = d).card : ℝ)
          * (Real.exp (-(q * d)) * (Nat.choose (n ^ 2) s : ℝ))
        = (((T.filter fun Y => hdist H Y = d).card : ℝ) * Real.exp (-(q * d)))
            * (Nat.choose (n ^ 2) s : ℝ) := by ring
      _ ≤ (Real.exp (C * d / Real.log n) * Real.exp (-(q * d))) * (Nat.choose (n ^ 2) s : ℝ) :=
          mul_le_mul_of_nonneg_right h3 hK
      _ ≤ Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ) :=
          mul_le_mul_of_nonneg_right hexp hK
  have hIcc : ((Finset.Icc n (n ^ 2)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (Finset.Icc n (n ^ 2)).card ≤ n ^ 2 := by
      rw [Nat.card_Icc]; omega
    exact_mod_cast this
  calc ((badMasks H s).card : ℝ)
      ≤ ((∑ Y ∈ T, (n ^ 2 - hdist H Y).choose s : ℕ) : ℝ) := by exact_mod_cast step1
    _ = ∑ Y ∈ T, (((n ^ 2 - hdist H Y).choose s : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ Y ∈ T, Real.exp (-(q * hdist H Y)) * (Nat.choose (n ^ 2) s : ℝ) :=
        Finset.sum_le_sum step2
    _ = ∑ d ∈ Finset.Icc n (n ^ 2),
          ((T.filter fun Y => hdist H Y = d).card : ℝ)
            * (Real.exp (-(q * d)) * (Nat.choose (n ^ 2) s : ℝ)) := step3
    _ ≤ ∑ d ∈ Finset.Icc n (n ^ 2),
          Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ) := Finset.sum_le_sum step4
    _ = ((Finset.Icc n (n ^ 2)).card : ℝ)
          * (Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ 2 * (Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ)) :=
        mul_le_mul_of_nonneg_right hIcc (mul_nonneg (Real.exp_pos _).le hK)
    _ = (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * (Nat.choose (n ^ 2) s : ℝ) := by ring

end L1
end LocalCount
