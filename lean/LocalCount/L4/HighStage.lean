import LocalCount.L4.LevelsCore
import LocalCount.L4.Open
import LocalCount.L4.DenseOpen

/-!
# A stage with an opening (plan §5, "High" stages)

An `(R, δ_{[m]}, ½)`-opening round, then the levels. The starting rate comes from the dense-sum bound
after an opening.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma log_quot_aOf {m k u : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hu : 1 ≤ u) {R : ℝ} (hR : 0 < R) :
    Real.log (3 * m * R ^ 2 / ((k : ℝ) * u)) = Real.log 3 + 2 * Real.log R - 1 + aOf m k u := by
  unfold aOf
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hw : (0 : ℝ) < (k : ℝ) * u := by positivity
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have h : 3 * (m : ℝ) * R ^ 2 / ((k : ℝ) * u) =
      (3 * R ^ 2 / Real.exp 1) * (Real.exp 1 * m / (k * u)) := by
    field_simp
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) he,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
  push_cast
  ring

lemma high_stage (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hm : L.m0 ≤ m) (hm2 : 2 ≤ m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m) {T : ℝ} (hT : a₀ ≤ T) (hT4 : 4 ≤ T)
    (hX : C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    {R : ℝ} (hR2 : 2 ≤ R) (hRm : R ≤ 2 * Real.log (3 * m) ^ 2)
    (σ : St m t) (hσ : σ.Inv P) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i, i ∉ σ.S → logc (σ.C i) ≤ B) :
    ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧
      logc σ.F ≤ logc σ'.F + (Real.log m + 1) * (t * Real.log 2) +
        (2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) +
          C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)))) * B ∧
      ∀ i, i ∉ σ'.S → logc (σ'.C i) ≤
        P.u * (2 * ((Real.log (2 * t + 2) +
            max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u +
          c1 / R ^ 2 * (T + Real.log 3 + 2 * Real.log R)) +
          2 * (C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))))) := by
  have hu1 : 1 ≤ P.u := P.one_le_u
  have hm1 : 1 ≤ m := by omega
  obtain ⟨σ1, hσ1, hF1, hS1, hlog1, hcard1, hcheap⟩ :=
    open_step L P hm2 hR2 σ hσ σ.S subset_rfl σ.C B hB0
      (fun A hA j hj => hσ.mem A hA j hj) (fun j hj => hB j hj)
  obtain ⟨s, σ2, hσ2, hF2, hS2, hlog2, hcard2, hk1s, ha1s, hsl, hH2⟩ :=
    levels_core L hOL hC2 P hm2 hu9 hum hT hT4 hX σ1 hσ1 σ.S hS1 σ.C B hB0
      (fun A hA j hj => hσ.mem A (hF1 hA) j hj) (fun j hj => hB j hj)
  have hwm : kseq m P.u s * P.u ≤ m := le_of_one_le_aOf hk1s hu1 ha1s
  have hdense := Hk_open_le L P hm hR2 hRm σ1.S σ1.v σ1.C hσ1.sub hcheap (kseq m P.u s) hk1s hwm
  rw [log_quot_aOf hm1 hk1s hu1 (R := R) (by linarith)] at hdense
  have hc1 : 0 ≤ c1 / R ^ 2 := by
    have : 0 ≤ c1 := by unfold c1; positivity
    positivity
  have hH0 : Hk P σ1.S σ1.C (kseq m P.u s) ≤
      (Real.log (2 * t + 2) + max 0 L.Cnu * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) / P.u +
        c1 / R ^ 2 * (T + Real.log 3 + 2 * Real.log R) := by
    refine le_trans hdense ?_
    have : Real.log 3 + 2 * Real.log R - 1 + aOf m (kseq m P.u s) P.u ≤
        T + Real.log 3 + 2 * Real.log R := by linarith
    have h2 := mul_le_mul_of_nonneg_left this hc1
    linarith
  have hu0 : (0 : ℝ) ≤ P.u := Nat.cast_nonneg _
  have hα1 : ((σ1.S \ σ.S).card : ℝ) * B ≤
      (2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))) * B :=
    mul_le_mul_of_nonneg_right hcard1 hB0
  have hα2 : ((σ2.S \ σ1.S).card : ℝ) * B ≤
      (C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)))) * B :=
    mul_le_mul_of_nonneg_right hcard2 hB0
  refine ⟨σ2, hσ2, hF2.trans hF1, ?_, ?_⟩
  · have e : (Real.log m + 1) * ((t : ℝ) * Real.log 2) =
        Real.log m * ((t : ℝ) * Real.log 2) + (t : ℝ) * Real.log 2 := by ring
    rw [e]
    have e2 : (2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) +
          C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)))) * B =
        (2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))) * B +
          (C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)))) * B := by ring
    rw [e2]
    linarith
  · intro i hi
    have h1 := logc_list_le P σ2.S σ2.v σ2.C hσ2.sub hi
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ hu0)
    linarith

end LocalCount.L4
