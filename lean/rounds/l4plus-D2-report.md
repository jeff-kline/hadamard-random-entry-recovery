# L4+ package D2: report

Branch `l4-plus-b`. CI runs (workflow_dispatch): 50525181796 failed (one rewrite error, `dot_comm` used twice, CheapClasses.lean:97); 50526498794 **success** (2 of 12 used; a third run 50526458477 was started by mistake on the old commit and cancelled). Log shows "Built LocalCount.L4Plus.DualInputs" and "Built LocalCount.L4Plus.CheapClasses"; `#print axioms` for `lower_dual`, `proj_mem_dual`, `cheap_classes_bound`, `cheap_classes`: [propext, choice, Quot.sound] only.

## Files
`lean/LocalCount/L4Plus/DualInputs.lean` (inputs), `lean/LocalCount/L4Plus/CheapClasses.lean` (proof); namespace `LocalCount.L4Plus.D2`; imports in `LocalCount.lean`; `#print axioms` also in `lean/L4PlusBAudit.lean`. Imports: Level.Defs, L4Plus.Height/Minimizer/ProjOrth/ImageCard/DualBound, Mathlib. Package A/B/D1 are used via `HeightData D` (so `D.ld`, `D.Phi`, `D.U`).

## DualInputs fields (no mention of classesMod, CheapWith, anchors, Hadamard)
```
Lam X : Set (Vec m) := {v | v ∈ X ∧ ∀ i, ∃ n : ℤ, v i = n}
Adual V : Set (Vec m) := {z | z ∈ V ∧ ∀ b ∈ Lam V, ∃ n : ℤ, dot z b = n}
Vol (G : Set (Vec m)) (X : Sub m) (t : ℝ) : Prop :=
  ∃ b : Fin (dim X) → Vec m, LinearIndependent ℚ b ∧ span ℚ (range b) = X ∧
    ((span ℤ (range b) : Submodule ℤ _) : Set _) = G ∩ X ∧
    (((Matrix.of fun i j => dot (b i) (b j)).det : ℚ) : ℝ) = exp (2*t)
Lower G B a : Prop := G ⊆ B ∧ ∀ X ≤ B, ∃ t, Vol G X t ∧ (dim X : ℝ) * a ≤ t
DualVolIdentity (D : HeightData) : Prop :=
  ∀ {m} (T V : Sub m), T ≤ V → Vol (Adual V) (V ⊓ orth T) (D.ld T - D.ld V)
CatalogueEstimate : Prop :=
  ∀ m, 3 ≤ m → ∀ R, 1 < R → ∀ k, 1 ≤ k → ∀ w, 0 ≤ w → ∀ (B : Sub m) (G : Set (Vec m)),
    Lower G B (-log R) → ∀ P : Finset (Vec m),
    (∀ z ∈ P, z ∈ G ∧ dot z z ≤ (m:ℚ)) →
    (∀ z ∈ P, ∃ X ≤ B, ∃ t, z ∈ X ∧ dim X < k ∧ Vol G X t ∧ t + dim X * log R ≤ w) →
    (P.card : ℝ) ≤ dualBound m k w R
```
## Theorems
- `lower_dual D hd R (1 ≤ R) W : Lower (Adual (D.U R W)) (D.U R W) (-Real.log R)`.
- `proj_mem_dual U y : projU U (toVec y) ∈ Adual U`.
- `cheap_classes D hd hc` (hd : DualVolIdentity D, hc : CatalogueEstimate):

Proved type:
```
∀ {m}, 3 ≤ m → ∀ R, 2 ≤ R → R ≤ 2 * log (3*m)^2 → ∀ W : Sub m,
  (classesMod ((box m m).filter fun x => normSq x ≤ m ∧ CheapWith D.Phi D.U R W x) (orth (D.U R W)) : ℝ)
    ≤ exp ((10000000:ℝ) * (m:ℝ)^((2:ℝ)/5) * log (3*m)^4)
```
Field type: identical with `m0 := 3`, `Cnu := 10000000`, `Phi := D.Phi`, `U := D.U`. Use `m0 := 3, Cnu := 10000000, cheap_classes := @cheap_classes D hd hc` (implicit m).

## Deviations from the plan
- **Flagged:** lattices are `Set (Vec m)`, not `Submodule ℤ`; `Vol` compares `span ℤ (range b)` as a set with `G ∩ X`. Equivalent in content, avoids proving A(V) a submodule. Unify with package C's `Vol`/`Lower` at merge (C may use Submodule; then coerce).
- `DualVolIdentity` is parametrised by `HeightData D` (needed to mention d = ld), and `CatalogueEstimate` is closed (no D).
- The squared-norm condition is `dot z z ≤ (m : ℚ)`.
- No other input changed; the ball estimate is not used in D2 and is not included.
- Nothing stalled; no changes outside the permitted files.
