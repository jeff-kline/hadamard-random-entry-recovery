# L4+ package C report

Branch `l4-plus`, base bf009fa. Commits a750826 (first draft) and the fix commit after it. CI runs: 50526090060 (failed, one implicit-argument error in `lower_quot`), **50527434272 (success)**. 2 of 12 runs used. The log shows "Built LocalCount.L4Plus.Inputs" and "Built LocalCount.L4Plus.QuotCount". The extended strict step passes. Axioms for `lower_quot` and `quot_count` are [propext, Classical.choice, Quot.sound].

Files: `lean/LocalCount/L4Plus/Inputs.lean`, `lean/LocalCount/L4Plus/QuotCount.lean`; imports in `lean/LocalCount.lean`; `lean/L4PlusAudit.lean` (import and `#check`/`#print axioms`); `.github/workflows/lean.yml` (the package A step now takes closure and build target `LocalCount.L4Plus.QuotCount` and checks `lower_quot` and `quot_count`).
Note for the merge with package D2: both touch that workflow step and `LocalCount.lean`/`L4PlusAudit.lean`; expect trivial conflicts.

## Inputs.lean (namespace `LocalCount.L4Plus`; sets are `Set (Vec m)`)
```lean
def gramDet {k} (b : Fin k → Vec m) : ℚ := (Matrix.of fun i j => dot (b i) (b j)).det
def Vol (G : Set (Vec m)) (X : Sub m) (t : ℝ) : Prop :=
  ∃ b : Fin (dim X) → Vec m, LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = X ∧
    ((Submodule.span ℤ (Set.range b) : Submodule ℤ (Vec m)) : Set (Vec m)) = G ∩ (X : Set (Vec m)) ∧
    ((gramDet b : ℚ) : ℝ) = Real.exp (2 * t)
def Lower (G : Set (Vec m)) (B : Sub m) (a : ℝ) : Prop :=
  G ⊆ (B : Set (Vec m)) ∧ ∀ X : Sub m, X ≤ B → ∃ t : ℝ, Vol G X t ∧ (dim X : ℝ) * a ≤ t
def Lam (V : Sub m) : Set (Vec m) := {y | y ∈ V ∧ ∃ z : IVec m, toVec z = y}
def Q (T V : Sub m) : Set (Vec m) := coprojU T '' Lam V
def QuotVol (D : HeightData) : Prop :=
  ∀ {m} (T V : Sub m), T ≤ V → Vol (Q T V) (V ⊓ orth T) (D.ld V - D.ld T)
def BallEstimate : Prop :=
  ∀ {m} (B : Sub m) (G : Set (Vec m)) (N h D : ℝ), 0 < N → 1 ≤ h → 1 ≤ D → (m : ℝ) ≤ h * N →
    ∀ P : Finset (Vec m), (↑P : Set (Vec m)) ⊆ G → (∀ z ∈ P, ((dot z z : ℚ) : ℝ) ≤ 4 * N) →
    Lower G B (Real.log D) →
    Real.log (max 1 (P.card : ℝ)) ≤ c1 * (N / D ^ 2) * Real.log (3 * h * D ^ 2)
structure Inputs (D : HeightData) : Prop where
  quot_vol : QuotVol D
  ball : BallEstimate
```
Also `Vol.congr` (Vol depends only on G ∩ X). No field mentions `classesMod`, `CheapWith`, anchors or Hadamard matrices. `Inputs` is part 1; D2 and later parts will need more fields (the dual identity, catalogue estimate).

## QuotCount.lean
- `lower_quot (D) (hQ : QuotVol D) (R : ℝ) (S) : Lower (Q (D.U R S) S) (S ⊓ orth (D.U R S)) (Real.log R)`. It holds for every real R (not only R ≥ 1), because package A's `*_gen` lemmas are general.
- `quot_count (D) (I : Inputs D)`:
```lean
∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ (S : Sub m) (F : Finset (IVec m)) (r : ℝ),
  1 ≤ r ^ 2 → r ^ 2 ≤ m → (∀ y ∈ F, (normSq y : ℝ) ≤ r ^ 2) →
  (∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ S) →
  (classesMod F (D.U R S) : ℝ) ≤ Real.exp (c1 * (r ^ 2 / R ^ 2) * Real.log (3 * m * R ^ 2 / r ^ 2))
```
The `LatticeFacts.quot_count` field has the same text with `L.U` for `D.U`. Filling the field needs `U := fun {m} => D.U` and `quot_count D I`; this should unify, but it has not been tested against an actual `LatticeFacts` instance.

## Route and deviations
- As planned: V = U ⊔ X, (U ⊔ X) ⊓ U^⊥ = X, G ∩ X = Q(U,V) ∩ X, quotient identity, minimality via `Phi_le_gen` and `dim_split`. Empty F handled separately. P = {q_U(y − y₀)}, `classesMod_eq_card_coproj_sub`, squared norm via (a−b)² ≤ 2a²+2b² over ℤ (no square root, so negative r is harmless), ball with N = r², h = m/r², D = R.
- No input differs from the plan. Choices: sets instead of submodules for G and Λ; `Lam` requires integrality through an `IVec` witness; Gram determinant taken in ℚ and cast to ℝ.
- `QuotVol` is stated for height data `D` (it mentions `D.ld`). It is the only field tied to package A.
- Not proved here (inputs): both fields are assumptions. Their satisfiability was checked by the fidelity review, not by Lean.
