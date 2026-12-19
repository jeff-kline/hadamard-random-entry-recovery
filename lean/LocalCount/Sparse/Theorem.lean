import LocalCount.Defs
import LocalCount.Sparse.Final

/-!
# Proposition 5.2 (sparse range), pinned statement

For every `n × n` sign matrix `H` and `n ≤ d ≤ n²`, with `δ = d/n²` and `L = log(e/δ)`,
`log max(1, N_H(d)) ≤ C d √δ L²` for an absolute constant `C`. Here `N_H(d) = localCount H d` is
the number of Hadamard matrices within Hamming distance `d` of `H`. Unconditional: the proof
(`LocalCount.Sparse.*`) is a counting form of the paper's sample-and-decode argument and uses no
lattice facts.
-/

noncomputable section

namespace LocalCount

/-- **Proposition 5.2 (sparse range).** -/
theorem sparse_range :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
      Real.log (max 1 (localCount H d : ℝ)) ≤
        C * d * Real.sqrt ((d : ℝ) / n ^ 2) * Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2 := by
  exact Sparse.sparse_range_proof

end LocalCount
