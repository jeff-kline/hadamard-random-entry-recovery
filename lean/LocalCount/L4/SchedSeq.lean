import LocalCount.L4.State
import LocalCount.L4.Sched

/-!
# The multiplier sequence `k₀ = 1, k_{i+1} = k_i ⌊e^{a_i/2}⌋` and its stopping index (plan §4)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

lemma aOf_mul {m k u c : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hu : 1 ≤ u) (hc : 1 ≤ c) :
    aOf m (k * c) u = aOf m k u - Real.log c := by
  unfold aOf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h : Real.exp 1 * (m : ℝ) / (((k * c : ℕ) : ℝ) * u) =
      (Real.exp 1 * m / (k * u)) / c := by
    push_cast
    rw [div_div]
    congr 1
    ring
  have hpos : 0 < Real.exp 1 * (m : ℝ) / (k * u) := by positivity
  rw [h, Real.log_div hpos.ne' hc'.ne']

lemma one_le_aOf {m k u : ℕ} (hk : 1 ≤ k) (hu : 1 ≤ u) (hw : k * u ≤ m) : 1 ≤ aOf m k u := by
  unfold aOf
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hw' : ((k : ℝ) * u) ≤ m := by exact_mod_cast hw
  have hpos : 0 < (k : ℝ) * u := by positivity
  have hpos2 : 0 < Real.exp 1 * (m : ℝ) / (k * u) := by
    have : (0 : ℝ) < m := lt_of_lt_of_le hpos hw'
    positivity
  rw [Real.le_log_iff_exp_le hpos2, le_div_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hw' (Real.exp_pos 1).le

/-- The multiplier sequence. -/
def kseq (m u : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => kseq m u n * cOf m (kseq m u n) u

lemma kseq_zero (m u : ℕ) : kseq m u 0 = 1 := rfl

lemma kseq_succ (m u n : ℕ) : kseq m u (n + 1) = kseq m u n * cOf m (kseq m u n) u := rfl

lemma kseq_prop {m u : ℕ} (hu1 : 1 ≤ u) (hum : u ≤ m) {T : ℝ} (hT : 4 ≤ T) :
    ∀ n, (∀ i < n, T ≤ aOf m (kseq m u i) u) →
      1 ≤ kseq m u n ∧ 1 ≤ aOf m (kseq m u n) u ∧
        aOf m (kseq m u n) u ≤ aOf m 1 u - n := by
  intro n
  induction n with
  | zero =>
    intro _
    rw [kseq_zero]
    refine ⟨le_rfl, one_le_aOf le_rfl hu1 (by simpa using hum), by simp⟩
  | succ n ih =>
    intro hall
    have hprev : ∀ i < n, T ≤ aOf m (kseq m u i) u := fun i hi => hall i (Nat.lt_succ_of_lt hi)
    obtain ⟨hk1, ha1, hale⟩ := ih hprev
    have hTn := hall n (Nat.lt_succ_self n)
    obtain ⟨hc1, h2, h3, h4⟩ := a_step (le_trans hT hTn) (c := cOf m (kseq m u n) u) rfl
    have hm1 : 1 ≤ m := le_trans hu1 hum
    have hmul : aOf m (kseq m u (n + 1)) u =
        aOf m (kseq m u n) u - Real.log (cOf m (kseq m u n) u) :=
      aOf_mul hm1 hk1 hu1 hc1
    refine ⟨?_, ?_, ?_⟩
    · rw [kseq_succ]
      exact Nat.mul_pos hk1 hc1
    · rw [hmul]
      linarith
    · rw [hmul]
      push_cast
      linarith

lemma a_succ_le {m u : ℕ} (hu1 : 1 ≤ u) (hum : u ≤ m) {T : ℝ} (hT : 4 ≤ T) {i : ℕ}
    (hi : ∀ j < i, T ≤ aOf m (kseq m u j) u) (hTi : T ≤ aOf m (kseq m u i) u) :
    aOf m (kseq m u (i + 1)) u ≤ 3 / 4 * aOf m (kseq m u i) u := by
  obtain ⟨hk1, _, _⟩ := kseq_prop hu1 hum hT i hi
  obtain ⟨hc1, h2, h3, h4⟩ := a_step (le_trans hT hTi) (c := cOf m (kseq m u i) u) rfl
  have hm1 : 1 ≤ m := le_trans hu1 hum
  have hmul : aOf m (kseq m u (i + 1)) u =
      aOf m (kseq m u i) u - Real.log (cOf m (kseq m u i) u) :=
    aOf_mul hm1 hk1 hu1 hc1
  rw [hmul]
  linarith

/-- The stopping index of the schedule. -/
lemma exists_sched {m u : ℕ} (hu1 : 1 ≤ u) (hum : u ≤ m) {T : ℝ} (hT : 4 ≤ T) :
    ∃ s : ℕ, (∀ i < s, T ≤ aOf m (kseq m u i) u) ∧ aOf m (kseq m u s) u < T ∧
      1 ≤ kseq m u s ∧ 1 ≤ aOf m (kseq m u s) u := by
  have hex : ∃ n, aOf m (kseq m u n) u < T := by
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := exists_nat_gt (aOf m 1 u)
    obtain ⟨_, h1, h2⟩ := kseq_prop hu1 hum hT n (fun i _ => h i)
    linarith
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, ?_⟩
  · intro i hi
    exact not_lt.mp (Nat.find_min hex hi)
  · have := kseq_prop hu1 hum hT (Nat.find hex)
      (fun i hi => not_lt.mp (Nat.find_min hex hi))
    exact ⟨this.1, this.2.1⟩

end LocalCount.L4
