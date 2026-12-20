import LocalCount.Level.LawCompat
import LocalCount.Level.EntropyExperimentProof

/-!
# Proposition 3.1, step 1 (round 15, plan item E6): the law and its mean size

From `entropy_experiment` and `law_exists`: for the data of Proposition 3.1 there is a law `μ`
supported on permitted sets with `𝔼_μ|J| ≤ 3 e m e^{-a/4}`, such that every type of rate above `Θ`
is bad with `μ`-probability above `β`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

/-- A law supported on sets of size at most `B` has mean size at most `B`. -/
theorem Law.meanCard_le {m : ℕ} (μ : Law m) {B : ℝ} (h : ∀ J, μ.w J ≠ 0 → (J.card : ℝ) ≤ B) :
    μ.meanCard ≤ B := by
  unfold Law.meanCard
  calc ∑ J, μ.w J * J.card ≤ ∑ J, μ.w J * B := by
        apply Finset.sum_le_sum
        intro J _
        by_cases h0 : μ.w J = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (h J h0) (μ.nonneg J)
    _ = B := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- The permitted-set size is at most `3 e m e^{-a/4}`: with `w = k u > 0` and
`a = log (e m / w)`, `c = ⌊e^{a/2}⌋`, one has `c w e^{a/4} ≤ e m e^{-a/4}`. -/
theorem permitted_le {m : ℕ} (hm : 0 < m) {w : ℝ} (hw : 0 < w) :
    3 * (⌊Real.exp (Real.log (Real.exp 1 * m / w) / 2)⌋₊ : ℝ) * w *
        Real.exp (Real.log (Real.exp 1 * m / w) / 4) ≤
      3 * Real.exp 1 * m * Real.exp (-(Real.log (Real.exp 1 * m / w) / 4)) := by
  set a : ℝ := Real.log (Real.exp 1 * m / w) with ha
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : 0 < Real.exp 1 * m / w := by positivity
  have hexp : Real.exp a = Real.exp 1 * m / w := Real.exp_log hq
  have hwa : w = Real.exp 1 * m * Real.exp (-a) := by
    have h1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [Real.exp_neg, hexp]
    field_simp
  have h1 : (⌊Real.exp (a / 2)⌋₊ : ℝ) ≤ Real.exp (a / 2) := Nat.floor_le (Real.exp_pos _).le
  have h2 : Real.exp (a / 2) * Real.exp (-a) * Real.exp (a / 4) = Real.exp (-(a / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hE : (0 : ℝ) < Real.exp (a / 4) := Real.exp_pos _
  calc 3 * (⌊Real.exp (a / 2)⌋₊ : ℝ) * w * Real.exp (a / 4)
      ≤ 3 * Real.exp (a / 2) * w * Real.exp (a / 4) := by gcongr
    _ = 3 * Real.exp 1 * m * (Real.exp (a / 2) * Real.exp (-a) * Real.exp (a / 4)) := by
        rw [hwa]; ring
    _ = 3 * Real.exp 1 * m * Real.exp (-(a / 4)) := by rw [h2]

/-- **Step 1 of Proposition 3.1.** There are constants `a₀`, `C₃` such that for the data of
Proposition 3.1 there is a law `μ` with `𝔼_μ|J| ≤ 3 e m e^{-a/4}` under which every type of rate
above `Θ` is bad with probability above `β`. -/
theorem level_law_exists :
    ∃ a₀ C₃ : ℝ, ∀ (m t : ℕ) (P : RowProblem m t) (S : Finset (Fin t)) (aS : Fin t → IVec m)
      (C : Fin t → Finset (IVec m)), (∀ i, i ∉ S → C i ⊆ K P aS S i) → ∀ (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let β : ℝ := a ^ (-(3 : ℝ))
      let d₀ : ℝ := k * (m : ℝ) ^ ((4 : ℝ) / 5)
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      let Θ : ℝ := (1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
        (C₃ + 1) * a ^ (-(1 : ℝ) / 3)
      ∃ μ : Law m, μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) ∧
        ∀ τ : TypeT (Zset P S C) k P.u, Θ < τ.rate →
          β < μ.prob fun J => ¬ τ.Good L R β d₀ J := by
  obtain ⟨a₀, C₃, h⟩ := entropy_experiment_proved L
  refine ⟨a₀, C₃, ?_⟩
  intro m t P S aS C hC k hk hu w a ha R β d₀ c Θ
  have hent := h m t P S aS C hC k hk hu ha
  obtain ⟨μ, hperm, hμ⟩ := law_exists_c L P S C k C₃ hk hent
  refine ⟨μ, ?_, hμ⟩
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) P.two_le_m
  have hw : 0 < w := by
    have h1 : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
    exact mul_pos h1 h2
  exact (Law.meanCard_le μ hperm).trans (permitted_le hm hw)

end LocalCount.Level
