import LocalCount.Defs
import LocalCount.Level.Defs

/-!
# L4 contracts

Pinned interfaces for the conditional L4 assembly (`L4-plan.md`, section 3).

* `RowsBound B` : Theorem 4.1 for finite families of realizations of a row problem.
* `SparseBound S` : the quantified body of Proposition 5.2 (`sparse_range`), constant named.
* `DenseBound B` : the dense-range estimate for `localCount` obtained from `RowsBound B`.

None of these is an axiom; they are arguments of the reductions `dense_of_rows` and `combine`.
-/

noncomputable section

namespace LocalCount.L4

/-- Theorem 4.1 for finite families of realizations. -/
def RowsBound (B : ℝ) : Prop :=
  ∀ {m t : ℕ} (P : Level.RowProblem m t), P.u ≤ m →
    ∀ F : Finset (Fin t → Level.IVec m), (∀ A ∈ F, Level.IsRealization P A) →
      Real.log (max 1 (F.card : ℝ)) ≤
        B * ((m : ℝ) * P.u / Real.log m + (m : ℝ) ^ ((39 : ℝ) / 20))

/-- The body of Proposition 5.2 (`sparse_range`) with the constant `S` named. -/
def SparseBound (S : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
    Real.log (max 1 (localCount H d : ℝ)) ≤
      S * d * Real.sqrt ((d : ℝ) / n ^ 2) * Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2

/-- The dense-range estimate. -/
def DenseBound (B : ℝ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
    Real.log (max 1 (localCount H d : ℝ)) ≤
      48 * B * d / Real.log n + 6 * B * (n : ℝ) ^ ((39 : ℝ) / 20) +
        (n : ℝ) * Real.log 2 + 2 * (n : ℝ) * Real.log ((n : ℝ) + 1)

end LocalCount.L4
