import LocalCount.L4.LevelsCore

/-!
# A stage without an opening (plan §5, "Low" stages)

The starting rate comes from the `ℓ¹` count: `H_{k_s} ≤ a_s + log 3 < T + log 3`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma low_stage (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hm2 : 2 ≤ m)
    (hu9 : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u) (hum : P.u ≤ m) {T : ℝ} (hT : a₀ ≤ T) (hT4 : 4 ≤ T)
    (hX : C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2)
    (σ : St m t) (hσ : σ.Inv P) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ i, i ∉ σ.S → logc (σ.C i) ≤ B) :
    ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧ σ.S ⊆ σ'.S ∧
      logc σ.F ≤ logc σ'.F + Real.log m * (t * Real.log 2) + ((σ'.S \ σ.S).card : ℝ) * B ∧
      ((σ'.S \ σ.S).card : ℝ) ≤
        C₂ * m / Real.log m * (T ^ (-(4 : ℝ)) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) ∧
      ∀ i, i ∉ σ'.S → logc (σ'.C i) ≤ P.u * (2 * (T + Real.log 3) + 1) := by
  have hu1 : 1 ≤ P.u := P.one_le_u
  have hm1 : 1 ≤ m := by omega
  obtain ⟨s, σ', hσ', hF', hS', hlog', hcard', hk1s, ha1s, hsl, hH'⟩ :=
    levels_core L hOL hC2 P hm2 hu9 hum hT hT4 hX σ hσ σ.S subset_rfl σ.C B hB0
      (fun A hA j hj => hσ.mem A hA j hj) (fun j hj => hB j hj)
  have hH0 : Hk P σ.S σ.C (kseq m P.u s) ≤ Real.log 3 + aOf m (kseq m P.u s) P.u := by
    have h1 := Hk_le_l1 P σ.S σ.C (kseq m P.u s) hk1s (le_of_one_le_aOf hk1s hu1 ha1s)
    rw [log_three_aOf hm1 hk1s hu1] at h1
    exact h1
  have hHfin : Hk P σ'.S σ'.C 1 ≤ 2 * (T + Real.log 3) + 1 := by linarith
  have hu0 : (0 : ℝ) ≤ P.u := Nat.cast_nonneg _
  refine ⟨σ', hσ', hF', hS', hlog', hcard', ?_⟩
  intro i hi
  have h1 := logc_list_le P σ'.S σ'.v σ'.C hσ'.sub hi
  exact le_trans h1 (mul_le_mul_of_nonneg_left hHfin hu0)

end LocalCount.L4
