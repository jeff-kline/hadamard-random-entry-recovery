import Mathlib

/-!
# A finite two-player zero-sum game (generic form of Lemma 3.3)

If every mixed strategy `ν` on `ι` is "bad" for some column `j` (weight of `{i | B i j}` exceeds
`β`), then some mixed strategy `μ` on `κ` makes every row `i` have `μ`-weight of `{j | B i j}`
exceeding `β`.  Proof: Sion's minimax theorem on the product of two standard simplices.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Proofs

def linF {ι : Type*} [Fintype ι] (c : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, c i • (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ)

lemma linF_apply {ι : Type*} [Fintype ι] (c : ι → ℝ) (x : ι → ℝ) :
    linF c x = ∑ i, c i * x i := by
  simp [linF, LinearMap.sum_apply]

theorem minimax_aux {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] (B : ι → κ → Prop)
    (β : ℝ)
    (h : ∀ ν ∈ stdSimplex ℝ ι, ∃ j, β < ∑ i, if B i j then ν i else 0) :
    ∃ μ ∈ stdSimplex ℝ κ, ∀ i, β < ∑ j, if B i j then μ j else 0 := by
  by_cases hι : Nonempty ι
  swap
  · rw [not_nonempty_iff] at hι
    obtain ⟨j0⟩ := ‹Nonempty κ›
    exact ⟨Pi.single j0 1, single_mem_stdSimplex ℝ j0, fun i => isEmptyElim i⟩
  obtain ⟨i0⟩ := hι
  obtain ⟨j0⟩ := ‹Nonempty κ›
  let b : ι → κ → ℝ := fun i j => if B i j then 1 else 0
  let f : (ι → ℝ) → (κ → ℝ) → ℝ := fun ν μ => ∑ i, ∑ j, ν i * (μ j * b i j)
  have hf1 : ∀ μ ν, f ν μ = linF (fun i => ∑ j, μ j * b i j) ν := by
    intro μ ν
    simp only [f, linF_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    ring
  have hf2 : ∀ ν μ, f ν μ = linF (fun j => ∑ i, ν i * b i j) μ := by
    intro ν μ
    simp only [f, linF_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    ring
  have hcont1 : ∀ μ, Continuous fun ν : ι → ℝ => f ν μ := by
    intro μ
    simp only [f]
    fun_prop
  have hcont2 : ∀ ν, Continuous fun μ : κ → ℝ => f ν μ := by
    intro ν
    simp only [f]
    fun_prop
  have hsad := Sion.exists_isSaddlePointOn (X := stdSimplex ℝ ι) (Y := stdSimplex ℝ κ) (f := f)
    ⟨Pi.single i0 1, single_mem_stdSimplex ℝ i0⟩ (convex_stdSimplex ℝ ι)
    (isCompact_stdSimplex ℝ ι)
    (fun μ _ => (hcont1 μ).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun μ _ => by
      have : (fun ν : ι → ℝ => f ν μ) = linF (fun i => ∑ j, μ j * b i j) := by
        funext ν; exact hf1 μ ν
      rw [this]
      exact ((linF _).convexOn (convex_stdSimplex ℝ ι)).quasiconvexOn)
    (convex_stdSimplex ℝ κ) ⟨Pi.single j0 1, single_mem_stdSimplex ℝ j0⟩
    (isCompact_stdSimplex ℝ κ)
    (fun ν _ => (hcont2 ν).upperSemicontinuous.upperSemicontinuousOn _)
    (fun ν _ => by
      have : (fun μ : κ → ℝ => f ν μ) = linF (fun j => ∑ i, ν i * b i j) := by
        funext μ; exact hf2 ν μ
      rw [this]
      exact ((linF _).concaveOn (convex_stdSimplex ℝ κ)).quasiconcaveOn)
  obtain ⟨ν, hν, μ, hμ, hs⟩ := hsad
  refine ⟨μ, hμ, ?_⟩
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, hi⟩ := hcon
  obtain ⟨j, hj⟩ := h ν hν
  have hsj := hs (Pi.single i 1) (single_mem_stdSimplex ℝ i) (Pi.single j 1)
    (single_mem_stdSimplex ℝ j)
  have e1 : f ν (Pi.single j 1) = ∑ i', if B i' j then ν i' else 0 := by
    rw [hf2, linF_apply, Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one, b]
      apply Finset.sum_congr rfl; intro i' _
      split_ifs <;> simp
    · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
    · intro h'; exact absurd (Finset.mem_univ j) h'
  have e2 : f (Pi.single i 1) μ = ∑ j', if B i j' then μ j' else 0 := by
    rw [hf1, linF_apply, Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one, b]
      apply Finset.sum_congr rfl; intro j' _
      split_ifs <;> simp
    · intro i' _ hi'; simp [Pi.single_eq_of_ne hi']
    · intro h'; exact absurd (Finset.mem_univ i) h'
  rw [e1, e2] at hsj
  linarith

end Proofs
end LocalCount.Level
