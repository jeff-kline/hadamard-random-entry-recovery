import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.L1.AllTargets
import LocalCount.L1.Recovery
import LocalCount.L1.Sampling

/-!
# Sampling models 2 and 3 of Theorem 1.1 (conditional on Theorem 1.2), main bounds
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma q_nonneg {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n) {q : ℝ}
    (hq : 2 * C / Real.log n ≤ q) : 0 ≤ q := by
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
  exact le_trans (div_nonneg (by linarith) hlog.le) hq

lemma agreeOn_iff_subset {n : ℕ} (M : Finset (Cell n)) (H Y : SignMatrix n) :
    AgreeOn M H Y ↔ M ⊆ univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2 := by
  constructor
  · intro h p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h p hp⟩
  · intro h p hp
    exact (Finset.mem_filter.mp (h hp)).2

theorem recovery_bernoulli_aux {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : IsHadamard H) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    ∑ M ∈ (univ.filter fun M : Finset (Cell n) => ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y),
        q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) := by
  have hq0 := q_nonneg hC hn hq
  have hw : ∀ M : Finset (Cell n), 0 ≤ q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) :=
    fun M => mul_nonneg (pow_nonneg hq0 _) (pow_nonneg (by linarith) _)
  obtain ⟨T, hT⟩ : ∃ T : Finset (SignMatrix n), T = (hadamards n).erase H := ⟨_, rfl⟩
  have stepA : ∑ M ∈ (univ.filter fun M : Finset (Cell n) =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y), q ^ M.card * (1 - q) ^ (n ^ 2 - M.card)
      ≤ ∑ Y ∈ T, ∑ M ∈ (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).powerset,
          q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) := by
    calc ∑ M ∈ (univ.filter fun M : Finset (Cell n) =>
          ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y), q ^ M.card * (1 - q) ^ (n ^ 2 - M.card)
        ≤ ∑ M ∈ (univ.filter fun M : Finset (Cell n) =>
          ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y),
            ∑ Y ∈ T, (if AgreeOn M H Y then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0) := by
          apply Finset.sum_le_sum
          intro M hM
          obtain ⟨-, Y, hY, hYH, hag⟩ := Finset.mem_filter.mp hM
          have hYT : Y ∈ T := by rw [hT, Finset.mem_erase]; exact ⟨hYH, hY⟩
          calc q ^ M.card * (1 - q) ^ (n ^ 2 - M.card)
              = (if AgreeOn M H Y then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0) :=
                (if_pos hag).symm
            _ ≤ ∑ Y' ∈ T,
                (if AgreeOn M H Y' then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0) :=
                Finset.single_le_sum
                  (f := fun Y' =>
                    if AgreeOn M H Y' then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0)
                  (fun Y' _ => by split_ifs; exacts [hw M, le_rfl]) hYT
      _ ≤ ∑ M : Finset (Cell n),
            ∑ Y ∈ T, (if AgreeOn M H Y then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun M _ _ => Finset.sum_nonneg (fun Y _ => by split_ifs; exacts [hw M, le_rfl]))
      _ = ∑ Y ∈ T, ∑ M : Finset (Cell n),
            (if AgreeOn M H Y then q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) else 0) :=
          Finset.sum_comm
      _ = ∑ Y ∈ T, ∑ M ∈ (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).powerset,
            q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) := by
          apply Finset.sum_congr rfl
          intro Y _
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext M
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset]
          exact agreeOn_iff_subset M H Y
  have stepB := exp_sum_bound hC hn hH hq (K := 1) zero_le_one
    (fun Y => (1 - q) ^ (hdist H Y))
    (fun Y _ _ => by
      have h1 : 1 - q ≤ Real.exp (-q) := Real.one_sub_le_exp_neg q
      have h2 : (1 - q) ^ (hdist H Y) ≤ (Real.exp (-q)) ^ (hdist H Y) :=
        pow_le_pow_left₀ (by linarith) h1 _
      have h3 : (Real.exp (-q)) ^ (hdist H Y) = Real.exp (-(q * hdist H Y)) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [mul_one]
      exact h2.trans h3.le)
  have stepC : ∑ Y ∈ T, ∑ M ∈ (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).powerset,
        q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) = ∑ Y ∈ T, (1 - q) ^ (hdist H Y) :=
    Finset.sum_congr rfl (fun Y _ => agree_weight H Y q)
  rw [stepC] at stepA
  rw [← hT] at stepB
  have := le_trans stepA stepB
  rw [mul_one] at this
  exact this

theorem recovery_replacement_aux {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : IsHadamard H) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (s : ℕ) (hs : q * (n : ℝ) ^ 2 ≤ s) :
    (((univ : Finset (Fin s → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * ((n : ℝ) ^ 2) ^ s := by
  have hn2pos : 0 < n ^ 2 := pow_pos (by omega) 2
  have hN' : ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by push_cast; ring
  have hq' : q * ((n ^ 2 : ℕ) : ℝ) ≤ s := by rw [hN']; exact hs
  have hN0 : ((n ^ 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn2pos.ne'
  obtain ⟨T, hT⟩ : ∃ T : Finset (SignMatrix n), T = (hadamards n).erase H := ⟨_, rfl⟩
  have hsub : ((univ : Finset (Fin s → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y)
      ⊆ T.biUnion (fun Y => Fintype.piFinset fun _ : Fin s =>
          (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2)) := by
    intro f hf
    obtain ⟨-, Y, hY, hYH, hag⟩ := Finset.mem_filter.mp hf
    rw [Finset.mem_biUnion]
    refine ⟨Y, ?_, ?_⟩
    · rw [hT, Finset.mem_erase]; exact ⟨hYH, hY⟩
    · rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hag (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))⟩
  have hcard : ((univ : Finset (Fin s → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card
      ≤ ∑ Y ∈ T, ((univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card) ^ s := by
    calc _ ≤ (T.biUnion (fun Y => Fintype.piFinset fun _ : Fin s =>
          (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ Y ∈ T, (Fintype.piFinset fun _ : Fin s =>
          (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2)).card := Finset.card_biUnion_le
      _ = _ := Finset.sum_congr rfl (fun Y _ => Fintype.card_piFinset_const _ _)
  have hreal : (((univ : Finset (Fin s → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card : ℝ)
      ≤ ∑ Y ∈ T, (((univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card : ℕ) : ℝ) ^ s := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at this
    exact this
  have hb := exp_sum_bound hC hn hH hq (K := ((n ^ 2 : ℕ) : ℝ) ^ s) (by positivity)
    (fun Y => (((univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card : ℕ) : ℝ) ^ s)
    (fun Y _ _ => by
      have hAg := agree_card_eq H Y
      have hd := hdist_le_sq H Y
      have hAg' : (univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card
          = n ^ 2 - hdist H Y := by omega
      show (((univ.filter fun p : Cell n => H p.1 p.2 = Y p.1 p.2).card : ℕ) : ℝ) ^ s ≤ _
      rw [hAg']
      have hr := ratio_pow_bound hn2pos hd hq'
      have e : (((n ^ 2 - hdist H Y : ℕ) : ℝ)) ^ s
          = (((n ^ 2 - hdist H Y : ℕ) : ℝ) / ((n ^ 2 : ℕ) : ℝ)) ^ s * ((n ^ 2 : ℕ) : ℝ) ^ s := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hN0)]
      rw [e]
      exact mul_le_mul_of_nonneg_right hr (by positivity))
  rw [← hT] at hb
  push_cast at hb
  exact le_trans hreal hb

end L1
end LocalCount
