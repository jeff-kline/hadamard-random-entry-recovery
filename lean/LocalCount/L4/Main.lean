import LocalCount.L4.Rows
import LocalCount.L4.Dense
import LocalCount.L4.Combine
import LocalCount.Sparse.Theorem

/-!
# L4 package E: the local count from the one-level statement

`sparse_bound_of_sparse_range`: Proposition 5.2 (`sparse_range`) gives `SparseBound S` with `1 ≤ S`.
`local_count_of_lattice`: chains `rows_of_lattice`, `dense_of_rows`, `combine`.
Conditional on `OneLevelStatement L` (Proposition 3.1) and the lattice package `L` only.
-/

noncomputable section

namespace LocalCount.L4

theorem sparse_bound_exists : ∃ S : ℝ, 1 ≤ S ∧ SparseBound S := by
  obtain ⟨C, hC⟩ := LocalCount.sparse_range
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro n hn H d hnd hd2
  refine le_trans (hC n hn H d hnd hd2) ?_
  have hnn : (0 : ℝ) ≤ (d : ℝ) * Real.sqrt ((d : ℝ) / n ^ 2) *
      Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2 := by positivity
  calc C * d * Real.sqrt ((d : ℝ) / n ^ 2) * Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2
      = C * ((d : ℝ) * Real.sqrt ((d : ℝ) / n ^ 2) *
          Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2) := by ring
    _ ≤ max 1 C * ((d : ℝ) * Real.sqrt ((d : ℝ) / n ^ 2) *
          Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hnn
    _ = max 1 C * d * Real.sqrt ((d : ℝ) / n ^ 2) *
          Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2 := by ring

theorem local_count_of_lattice (L : LocalCount.Level.LatticeFacts) (hOL : OneLevelStatement L) :
    ∃ C : ℝ, LocalCountBound C := by
  obtain ⟨B, hB1, hB⟩ := rows_of_lattice L hOL
  obtain ⟨S, hS1, hS⟩ := sparse_bound_exists
  obtain ⟨C, _, hC⟩ := combine hB1 hS1 (dense_of_rows hB hB1) hS
  exact ⟨C, hC⟩

end LocalCount.L4
