import LocalCount.Defs
import LocalCount.Adaptive.Strategy

/-!
# Concrete constants for the strategy (milestone M3a, deliverable form)

`eps j = 1 / (32 (j+1)²)`, `q j = min 1 (16 λ / eps j)`, `jstar` the least `j` with `q j = 1`,
`H = Nat.log 2 (ℓ / Δ) + 1`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def epsC (j : ℕ) : ℝ := 1 / (32 * ((j : ℝ) + 1) ^ 2)

def qC (lam : ℝ) (j : ℕ) : ℝ := min 1 (16 * lam / epsC j)

lemma epsC_pos (j : ℕ) : 0 < epsC j := by unfold epsC; positivity

lemma epsC_sum (m : ℕ) : ∑ j ∈ range m, epsC j ≤ 1 / 16 := by
  have key : ∀ m : ℕ, ∑ j ∈ range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hx : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hx1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        linarith
      have h0 : 2 / ((m : ℝ) + 1) - 2 / ((m : ℝ) + 1 + 1) - 1 / ((m : ℝ) + 1) ^ 2
          = ((m : ℝ)) / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1 + 1)) := by
        field_simp
        ring
      have h1 : 0 ≤ ((m : ℝ)) / (((m : ℝ) + 1) ^ 2 * ((m : ℝ) + 1 + 1)) := by positivity
      push_cast
      linarith
  have h2 : 0 ≤ 2 / ((m : ℝ) + 1) := by positivity
  calc ∑ j ∈ range m, epsC j
      = (1 / 32) * ∑ j ∈ range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        unfold epsC
        field_simp
    _ ≤ (1 / 32) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        linarith [key m]
    _ = 1 / 16 := by norm_num

lemma qC_ex {lam : ℝ} (hlam : 0 < lam) : ∃ j : ℕ, 1 ≤ 16 * lam / epsC j := by
  refine ⟨⌈1 / lam⌉₊, ?_⟩
  set N := ⌈1 / lam⌉₊ with hN
  have h1 : 1 / lam ≤ (N : ℝ) := Nat.le_ceil _
  have h2 : 1 ≤ (N : ℝ) * lam := by
    rw [div_le_iff₀ hlam] at h1
    exact h1
  have h3 : 16 * lam / epsC N = 512 * lam * ((N : ℝ) + 1) ^ 2 := by
    unfold epsC
    field_simp
    ring
  rw [h3]
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  nlinarith [mul_nonneg hN0 hlam.le, mul_nonneg (mul_nonneg hN0 hN0) hlam.le]

/-- The strategy parameters with the paper's constants. -/
def concrete (X : Finset (ι → Bool)) (lam : ℝ) (Δ : ℕ) (hlam : 0 < lam) (hΔ : 1 ≤ Δ)
    (hmin : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y)
    (hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2) :
    Setting ι where
  X := X
  lam := lam
  Δ := Δ
  eps := epsC
  q := qC lam
  jstar := Nat.find (qC_ex hlam)
  H := Nat.log 2 (Fintype.card ι / Δ) + 1
  lam_pos := hlam
  hX := hX
  Δ_pos := hΔ
  mind := hmin
  eps_nonneg := fun j => (epsC_pos j).le
  eps_sum := epsC_sum
  q_pos := fun j => lt_min one_pos (div_pos (by positivity) (epsC_pos j))
  q_le := fun j => min_le_left _ _
  q_sat := by
    have := Nat.find_spec (qC_ex hlam)
    unfold qC
    exact min_eq_left this
  rho_H := by
    have hΔ' : 0 < Δ := hΔ
    have h1 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card ι / Δ)
    have h2 : Fintype.card ι < 2 ^ (Nat.log 2 (Fintype.card ι / Δ) + 1) * Δ :=
      (Nat.div_lt_iff_lt_mul hΔ').mp h1
    have h3 : (Fintype.card ι : ℝ) < 2 ^ (Nat.log 2 (Fintype.card ι / Δ) + 1) * (Δ : ℝ) := by
      exact_mod_cast h2
    rw [div_lt_iff₀ (by positivity)]
    linarith

/-- **M3a, deliverable form.**  Under the λ-form hypothesis (6) with `λ > 0` and minimum distance
at least `Δ ≥ 1`, some strategy identifies every codeword of `X` in at most
`(Nat.log 2 (ℓ / Δ) + 2)²` rounds (and cost at most `ℓ` per round). -/
theorem identify_concrete (X : Finset (ι → Bool)) (lam : ℝ) (Δ : ℕ) (hlam : 0 < lam)
    (hΔ : 1 ≤ Δ) (hmin : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y)
    (hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2) :
    ∃ T : Strategy ι, ∀ x ∈ X, T.result x = x ∧
      T.cost x ≤ Fintype.card ι * (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 ∧
      T.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 :=
  identify (concrete X lam Δ hlam hΔ hmin hX)

end LocalCount.Adaptive
