import LocalCount.Adaptive.Defs

/-!
# Decision trees (Section 7, "A second application: decision trees"): definitions

A decision tree over `m` Boolean variables queries one variable at each internal node and outputs a
bit at each leaf. `DT m t` is the set of functions `{0,1}^m → {0,1}` computed by trees of depth at
most `t`, as a finset of truth tables. A truth table is a word indexed by the `2^m` points, so a
coordinate query (a query of `Adaptive.Strategy`) is a membership query.
-/

noncomputable section

namespace LocalCount.DecisionTree

/-- Decision trees over `m` Boolean variables. -/
inductive DTree (m : ℕ) : Type
  | leaf (b : Bool) : DTree m
  | node (i : Fin m) (lo hi : DTree m) : DTree m

namespace DTree

variable {m : ℕ}

/-- The function computed by a tree: at `node i lo hi`, follow `hi` if `x i` is true, else `lo`. -/
def eval : DTree m → (Fin m → Bool) → Bool
  | leaf b, _ => b
  | node i lo hi, x => if x i then hi.eval x else lo.eval x

/-- Depth: leaves have depth `0`. -/
def depth : DTree m → ℕ
  | leaf _ => 0
  | node _ lo hi => max lo.depth hi.depth + 1

end DTree

/-- `DT_t(m)`: the truth tables of functions computed by decision trees of depth at most `t`. -/
def DT (m t : ℕ) : Finset ((Fin m → Bool) → Bool) := by
  classical
  exact Finset.univ.filter (fun f => ∃ T : DTree m, T.depth ≤ t ∧ T.eval = f)

end LocalCount.DecisionTree
