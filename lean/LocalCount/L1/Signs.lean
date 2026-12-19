import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.L1.AllTargets
import LocalCount.L1.Recovery
import LocalCount.L1.Sampling

/-!
# Random signs (Corollary 1.7) -- helper lemmas

The objects `restr0`, `patterns0`, ... are verbatim copies of `restr`, `patterns`, ... from
`LocalCount.RandomSigns` (which cannot be imported here since it imports this file); the copies
are definitionally equal, and `RandomSigns.lean` closes its goals with `exact`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

def restr0 {n : ℕ} (M : Finset (Cell n)) (Y : SignMatrix n) : SignMatrix n :=
  fun i j => if (i, j) ∈ M then Y i j else false

def patterns0 {n : ℕ} (M : Finset (Cell n)) : Finset (SignMatrix n) :=
  (hadamards n).image (restr0 M)

def uniquePatterns0 {n : ℕ} (M : Finset (Cell n)) : Finset (SignMatrix n) :=
  (patterns0 M).filter fun P => ((hadamards n).filter fun Y => restr0 M Y = P).card = 1

def completionProb0 (n s : ℕ) : ℝ :=
  (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ)) /
    ((Nat.choose (n ^ 2) s : ℝ) * 2 ^ s)

def uniqueCompletionProb0 (n s : ℕ) : ℝ :=
  (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((uniquePatterns0 M).card : ℝ)) /
    ((Nat.choose (n ^ 2) s : ℝ) * 2 ^ s)

lemma restr0_eq_iff {n : ℕ} (M : Finset (Cell n)) (Y H : SignMatrix n) :
    restr0 M Y = restr0 M H ↔ AgreeOn M H Y := by
  constructor
  · intro h p hp
    have h1 := congrFun (congrFun h p.1) p.2
    have hp' : (p.1, p.2) ∈ M := by rw [Prod.mk.eta]; exact hp
    simp only [restr0, if_pos hp'] at h1
    exact h1.symm
  · intro h
    funext i j
    unfold restr0
    by_cases hm : (i, j) ∈ M
    · rw [if_pos hm, if_pos hm]
      exact (h (i, j) hm).symm
    · rw [if_neg hm, if_neg hm]

lemma card_good_le {n : ℕ} (M : Finset (Cell n)) :
    ((hadamards n).filter fun H => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card
      ≤ (uniquePatterns0 M).card := by
  obtain ⟨G, hG⟩ : ∃ G : Finset (SignMatrix n),
      G = (hadamards n).filter fun H => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y := ⟨_, rfl⟩
  rw [← hG]
  have hmem : ∀ H, H ∈ G ↔ H ∈ hadamards n ∧ ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y := by
    intro H; rw [hG, Finset.mem_filter]
  have hinj : Set.InjOn (restr0 M) (G : Set (SignMatrix n)) := by
    intro H1 h1 H2 h2 heq
    have h1' := (hmem H1).mp (Finset.mem_coe.mp h1)
    have h2' := (hmem H2).mp (Finset.mem_coe.mp h2)
    by_contra hne
    exact h1'.2 ⟨H2, h2'.1, Ne.symm hne, (restr0_eq_iff M H2 H1).mp heq.symm⟩
  have hsub : G.image (restr0 M) ⊆ uniquePatterns0 M := by
    intro P hP
    obtain ⟨H, hHG, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨hHh, hnb⟩ := (hmem H).mp hHG
    unfold uniquePatterns0
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · unfold patterns0
      exact Finset.mem_image_of_mem _ hHh
    · rw [Finset.card_eq_one]
      refine ⟨H, ?_⟩
      ext Y
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hY, hYe⟩
        by_contra hne
        exact hnb ⟨Y, hY, hne, (restr0_eq_iff M Y H).mp hYe⟩
      · rintro rfl
        exact ⟨hHh, rfl⟩
  calc G.card = (G.image (restr0 M)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma card_cells {n : ℕ} : (univ : Finset (Cell n)).card = n ^ 2 := by simp [sq]

lemma concave_log_bound {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    -(2 * x * Real.log 2) ≤ Real.log (1 - x) := by
  have h := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr (one_pos : (0 : ℝ) < 1))
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 2))
    (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have e : (1 - 2 * x) * 1 + 2 * x * (1 / 2) = 1 - x := by ring
  rw [e, one_div, Real.log_inv] at h
  linarith

lemma log_form {A P δ : ℝ} {s : ℕ} (hA : 0 < A) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (hlow : (1 - δ) * A / 2 ^ s ≤ P) (hup : P ≤ A / 2 ^ s) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * δ ∧ Real.logb 2 A = s + Real.logb 2 P + θ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have h1δ : 0 < 1 - δ := by linarith
  have hlowpos : 0 < (1 - δ) * A / 2 ^ s := by positivity
  have hP : 0 < P := lt_of_lt_of_le hlowpos hlow
  have hP1 : Real.log P ≤ Real.log A - s * Real.log 2 := by
    have := Real.log_le_log hP hup
    rwa [Real.log_div hA.ne' h2s.ne', Real.log_pow] at this
  have hP2 : Real.log (1 - δ) + Real.log A - s * Real.log 2 ≤ Real.log P := by
    have := Real.log_le_log hlowpos hlow
    rwa [Real.log_div (mul_pos h1δ hA).ne' h2s.ne', Real.log_mul h1δ.ne' hA.ne',
      Real.log_pow] at this
  have hconc := concave_log_bound hδ0 hδ
  refine ⟨(Real.log A - s * Real.log 2 - Real.log P) / Real.log 2, ?_, ?_, ?_⟩
  · exact div_nonneg (by linarith) hl2.le
  · rw [div_le_iff₀ hl2]
    nlinarith
  · simp only [Real.logb]
    field_simp
    ring

lemma signs_arith {A N Sp Su δ : ℝ} {s : ℕ} (hN : 0 < N) (hA : 0 < A)
    (hSp_le : Sp ≤ N * A) (hSu_le : Su ≤ Sp) (hSu_ge : A * (1 - δ) * N ≤ Su) (hSu0 : 0 ≤ Su) :
    (1 - δ) * A / 2 ^ s ≤ Sp / (N * 2 ^ s) ∧ Sp / (N * 2 ^ s) ≤ A / 2 ^ s ∧
      (1 - δ) * (Sp / (N * 2 ^ s)) ≤ Su / (N * 2 ^ s) := by
  have hN0 : N ≠ 0 := hN.ne'
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hden : (0 : ℝ) < N * 2 ^ s := mul_pos hN h2s
  have hSp0 : 0 ≤ Sp := le_trans hSu0 hSu_le
  have hlow : (1 - δ) * A / 2 ^ s ≤ Sp / (N * 2 ^ s) := by
    calc (1 - δ) * A / 2 ^ s = (A * (1 - δ) * N) / (N * 2 ^ s) := by field_simp
      _ ≤ Su / (N * 2 ^ s) := div_le_div_of_nonneg_right hSu_ge hden.le
      _ ≤ Sp / (N * 2 ^ s) := div_le_div_of_nonneg_right hSu_le hden.le
  have hup : Sp / (N * 2 ^ s) ≤ A / 2 ^ s := by
    calc Sp / (N * 2 ^ s) ≤ (N * A) / (N * 2 ^ s) := div_le_div_of_nonneg_right hSp_le hden.le
      _ = A / 2 ^ s := by field_simp
  refine ⟨hlow, hup, ?_⟩
  have hu_ge : (1 - δ) * A / 2 ^ s ≤ Su / (N * 2 ^ s) := by
    calc (1 - δ) * A / 2 ^ s = (A * (1 - δ) * N) / (N * 2 ^ s) := by field_simp
      _ ≤ Su / (N * 2 ^ s) := div_le_div_of_nonneg_right hSu_ge hden.le
  have hu0 : 0 ≤ Su / (N * 2 ^ s) := div_nonneg hSu0 hden.le
  have hp0 : 0 ≤ Sp / (N * 2 ^ s) := div_nonneg hSp0 hden.le
  by_cases h1 : 0 ≤ 1 - δ
  · calc (1 - δ) * (Sp / (N * 2 ^ s)) ≤ (1 - δ) * (A / 2 ^ s) :=
          mul_le_mul_of_nonneg_left hup h1
      _ = (1 - δ) * A / 2 ^ s := by ring
      _ ≤ _ := hu_ge
  · push_neg at h1
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg h1.le hp0) hu0

lemma completionProb0_le {n s : ℕ} (hs : s ≤ n ^ 2) :
    completionProb0 n s ≤ ((hadamards n).card : ℝ) / 2 ^ s := by
  have hchoose : (0 : ℝ) < (Nat.choose (n ^ 2) s : ℝ) := by exact_mod_cast Nat.choose_pos hs
  have hcardps : ((powersetCard s (univ : Finset (Cell n))).card : ℝ)
      = (Nat.choose (n ^ 2) s : ℝ) := by
    rw [Finset.card_powersetCard, card_cells]
  have hSp_le : (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ))
      ≤ (Nat.choose (n ^ 2) s : ℝ) * ((hadamards n).card : ℝ) := by
    calc (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ))
        ≤ ∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((hadamards n).card : ℝ) := by
          apply Finset.sum_le_sum
          intro M _
          unfold patterns0
          exact_mod_cast Finset.card_image_le
      _ = (Nat.choose (n ^ 2) s : ℝ) * ((hadamards n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardps]
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hden : (0 : ℝ) < (Nat.choose (n ^ 2) s : ℝ) * 2 ^ s := mul_pos hchoose h2s
  have hN0 : (Nat.choose (n ^ 2) s : ℝ) ≠ 0 := hchoose.ne'
  calc completionProb0 n s
      ≤ ((Nat.choose (n ^ 2) s : ℝ) * ((hadamards n).card : ℝ)) / ((Nat.choose (n ^ 2) s : ℝ) * 2 ^ s) :=
        div_le_div_of_nonneg_right hSp_le hden.le
    _ = ((hadamards n).card : ℝ) / 2 ^ s := by field_simp

theorem random_signs_aux {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (hne : (hadamards n).Nonempty) {q : ℝ} (hq : 2 * C / Real.log n ≤ q) (s : ℕ)
    (hs1 : q * (n : ℝ) ^ 2 ≤ s) (hs2 : s ≤ n ^ 2) (δ : ℝ)
    (hδ : δ = (n : ℝ) ^ 2 * Real.exp (-(q * n / 2))) :
    (1 - δ) * ((hadamards n).card : ℝ) / 2 ^ s ≤ completionProb0 n s ∧
      completionProb0 n s ≤ ((hadamards n).card : ℝ) / 2 ^ s ∧
      (1 - δ) * completionProb0 n s ≤ uniqueCompletionProb0 n s ∧
      completionProb0 n s ≤ Real.exp (C * (n : ℝ) ^ 2 / Real.log n - s * Real.log 2) ∧
      (δ ≤ 1 / 2 → ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 2 * δ ∧
        Real.logb 2 ((hadamards n).card : ℝ) = s + Real.logb 2 (completionProb0 n s) + θ) := by
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have hchoose : (0 : ℝ) < (Nat.choose (n ^ 2) s : ℝ) := by exact_mod_cast Nat.choose_pos hs2
  have h2s : (0 : ℝ) < 2 ^ s := by positivity
  have hden : (0 : ℝ) < (Nat.choose (n ^ 2) s : ℝ) * 2 ^ s := mul_pos hchoose h2s
  have hApos : 0 < ((hadamards n).card : ℝ) := by exact_mod_cast hne.card_pos
  have hA1 : (1 : ℝ) ≤ ((hadamards n).card : ℝ) := by exact_mod_cast hne.card_pos
  have hcardps : ((powersetCard s (univ : Finset (Cell n))).card : ℝ)
      = (Nat.choose (n ^ 2) s : ℝ) := by
    rw [Finset.card_powersetCard, card_cells]
  have hSp_le : (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ))
      ≤ (Nat.choose (n ^ 2) s : ℝ) * ((hadamards n).card : ℝ) := by
    calc (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ))
        ≤ ∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((hadamards n).card : ℝ) := by
          apply Finset.sum_le_sum
          intro M _
          unfold patterns0
          exact_mod_cast Finset.card_image_le
      _ = (Nat.choose (n ^ 2) s : ℝ) * ((hadamards n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcardps]
  have hSu_le : (∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((uniquePatterns0 M).card : ℝ))
      ≤ ∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((patterns0 M).card : ℝ) := by
    apply Finset.sum_le_sum
    intro M _
    unfold uniquePatterns0
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hSu0 : (0 : ℝ) ≤ ∑ M ∈ powersetCard s (univ : Finset (Cell n)),
      ((uniquePatterns0 M).card : ℝ) := Finset.sum_nonneg (fun M _ => Nat.cast_nonneg _)
  have hbad : ∀ H ∈ hadamards n, (Nat.choose (n ^ 2) s : ℝ) * (1 - δ) ≤
      (((powersetCard s (univ : Finset (Cell n))).filter
        fun M => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ) := by
    intro H hH
    have h1 := Finset.card_filter_add_card_filter_not
      (s := powersetCard s (univ : Finset (Cell n)))
      (fun M => ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y)
    have h1' : ((badMasks H s).card : ℝ) + (((powersetCard s (univ : Finset (Cell n))).filter
        fun M => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ)
        = (Nat.choose (n ^ 2) s : ℝ) := by
      rw [← hcardps]
      exact_mod_cast h1
    have h2 := recovery_aux hC hn (mem_hadamards.mp hH) hq s hs1
    rw [← hδ] at h2
    nlinarith
  have hdc : ∑ M ∈ powersetCard s (univ : Finset (Cell n)),
        (((hadamards n).filter fun H => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ)
      = ∑ H ∈ hadamards n, (((powersetCard s (univ : Finset (Cell n))).filter
        fun M => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ) := by
    calc ∑ M ∈ powersetCard s (univ : Finset (Cell n)),
          (((hadamards n).filter fun H => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ)
        = ∑ M ∈ powersetCard s (univ : Finset (Cell n)), ∑ H ∈ hadamards n,
            (if (¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y) then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl (fun M _ => Finset.natCast_card_filter _ _)
      _ = ∑ H ∈ hadamards n, ∑ M ∈ powersetCard s (univ : Finset (Cell n)),
            (if (¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y) then (1 : ℝ) else 0) :=
          Finset.sum_comm
      _ = ∑ H ∈ hadamards n, (((powersetCard s (univ : Finset (Cell n))).filter
          fun M => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ) :=
          (Finset.sum_congr rfl (fun H _ => Finset.natCast_card_filter _ _)).symm
  have hSu_ge : ((hadamards n).card : ℝ) * (1 - δ) * (Nat.choose (n ^ 2) s : ℝ)
      ≤ ∑ M ∈ powersetCard s (univ : Finset (Cell n)), ((uniquePatterns0 M).card : ℝ) := by
    calc ((hadamards n).card : ℝ) * (1 - δ) * (Nat.choose (n ^ 2) s : ℝ)
        = ∑ H ∈ hadamards n, (Nat.choose (n ^ 2) s : ℝ) * (1 - δ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ H ∈ hadamards n, (((powersetCard s (univ : Finset (Cell n))).filter
          fun M => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ) :=
          Finset.sum_le_sum (fun H hH => hbad H hH)
      _ = ∑ M ∈ powersetCard s (univ : Finset (Cell n)),
          (((hadamards n).filter fun H => ¬ ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y).card : ℝ) :=
          hdc.symm
      _ ≤ _ := Finset.sum_le_sum (fun M _ => by exact_mod_cast card_good_le M)
  obtain ⟨hlow, hup, hu⟩ := signs_arith (s := s) hchoose hApos hSp_le hSu_le hSu_ge hSu0
  have hlow' : (1 - δ) * ((hadamards n).card : ℝ) / 2 ^ s ≤ completionProb0 n s := hlow
  have hup' : completionProb0 n s ≤ ((hadamards n).card : ℝ) / 2 ^ s := hup
  refine ⟨hlow', hup', hu, ?_, ?_⟩
  · -- the exponential bound
    obtain ⟨H0, hH0⟩ := hne
    have hlogA : Real.log ((hadamards n).card : ℝ) ≤ C * (n : ℝ) ^ 2 / Real.log n := by
      have h := hC n hn H0 (n ^ 2) (Nat.le_self_pow (two_ne_zero) n) le_rfl
      have hloc : localCount H0 (n ^ 2) = (hadamards n).card := by
        unfold localCount
        congr 1
        apply Finset.filter_true_of_mem
        intro Y _
        exact hdist_le_sq H0 Y
      rw [hloc, max_eq_right hA1] at h
      push_cast at h
      exact h
    have hA_le : ((hadamards n).card : ℝ) ≤ Real.exp (C * (n : ℝ) ^ 2 / Real.log n) :=
      calc ((hadamards n).card : ℝ) = Real.exp (Real.log ((hadamards n).card : ℝ)) :=
            (Real.exp_log hApos).symm
        _ ≤ _ := Real.exp_le_exp.mpr hlogA
    have h2s' : (2 : ℝ) ^ s = Real.exp (s * Real.log 2) := by
      rw [Real.exp_natCast_mul, Real.exp_log (by norm_num)]
    calc completionProb0 n s ≤ ((hadamards n).card : ℝ) / 2 ^ s := hup'
      _ ≤ Real.exp (C * (n : ℝ) ^ 2 / Real.log n) / Real.exp (s * Real.log 2) := by
          rw [← h2s']
          exact div_le_div_of_nonneg_right hA_le h2s.le
      _ = Real.exp (C * (n : ℝ) ^ 2 / Real.log n - s * Real.log 2) := by rw [Real.exp_sub]
  · intro hδ12
    exact log_form hApos hδ0 hδ12 hlow' hup'

end L1
end LocalCount
