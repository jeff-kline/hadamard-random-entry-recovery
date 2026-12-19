import LocalCount.Level.Defs

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

/-- A finitely supported probability distribution on types. -/
structure TypeDist {m : ℕ} (Z : Finset (IVec m)) (k u : ℕ) where
  supp : Finset (TypeT Z k u)
  wt : TypeT Z k u → ℝ
  nonneg : ∀ τ, 0 ≤ wt τ
  sum_one : ∑ τ ∈ supp, wt τ = 1

end LocalCount.Level
