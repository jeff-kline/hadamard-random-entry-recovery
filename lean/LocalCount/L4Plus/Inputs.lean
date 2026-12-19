import LocalCount.L4Plus.Minimizer
import LocalCount.L4Plus.ProjOrth

/-!
# L4+ inputs, part 1: volume predicates, the quotient identity and the ball estimate

Explicit rational formulations of two external inputs (plan section 3). No field mentions
`classesMod`, `CheapWith`, anchors or Hadamard matrices.

* `Vol G X t`: there is a rational basis of `X` whose integer span is exactly `G ∩ X` and whose Gram
  determinant is `exp (2 t)`. So `t` is a log covolume.
* `Lower G B a`: `G ⊆ B` and every rational `X ≤ B` carries a volume `t ≥ (dim X) a`.
* `QuotVol D`: the first volume identity, `Vol (Q T V) (V ∩ T^⊥) (d V - d T)` for `T ≤ V`, where
  `d = D.ld` is the log determinant of the height data `D`.
* `BallEstimate`: the centred finite-subset ball estimate, with rate `N / D^2`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section
open Classical

namespace LocalCount.L4Plus

variable {m : ℕ}

/-- The Gram determinant of a family of rational vectors. -/
def gramDet {k : ℕ} (b : Fin k → Vec m) : ℚ := (Matrix.of fun i j => dot (b i) (b j)).det

/-- `Vol G X t`: `X` has a rational basis `b`, with `ℤ`-span exactly `G ∩ X`, and Gram determinant
`exp (2 t)`. -/
def Vol (G : Set (Vec m)) (X : Sub m) (t : ℝ) : Prop :=
  ∃ b : Fin (dim X) → Vec m, LinearIndependent ℚ b ∧ Submodule.span ℚ (Set.range b) = X ∧
    ((Submodule.span ℤ (Set.range b) : Submodule ℤ (Vec m)) : Set (Vec m))
      = G ∩ (X : Set (Vec m)) ∧
    ((gramDet b : ℚ) : ℝ) = Real.exp (2 * t)

/-- `Lower G B a`: `G ⊆ B` and every rational subspace `X ≤ B` has log covolume at least
`(dim X) a`. -/
def Lower (G : Set (Vec m)) (B : Sub m) (a : ℝ) : Prop :=
  G ⊆ (B : Set (Vec m)) ∧ ∀ X : Sub m, X ≤ B → ∃ t : ℝ, Vol G X t ∧ (dim X : ℝ) * a ≤ t

/-- The integer points `Λ(V)` of a rational subspace. -/
def Lam (V : Sub m) : Set (Vec m) := {y | y ∈ V ∧ ∃ z : IVec m, toVec z = y}

/-- The quotient lattice `Q(T,V) = q_T Λ(V)`. -/
def Q (T V : Sub m) : Set (Vec m) := coprojU T '' Lam V

/-- The first volume identity, over the height data `D`: for `T ≤ V` the quotient lattice
`Q(T,V)` has log covolume `d V - d T` in `V ∩ T^⊥`. -/
def QuotVol (D : HeightData) : Prop :=
  ∀ {m : ℕ} (T V : Sub m), T ≤ V → Vol (Q T V) (V ⊓ orth T) (D.ld V - D.ld T)

/-- The centred finite-subset ball estimate (Proposition 2.3 with `A = 2`, rank at most `m`), with
rate `N / D^2`: if `Lower G B (log D)`, a finite `P ⊆ G` of squared norms at most `4 N` has
`log max(1,|P|) ≤ c₁ (N / D²) log (3 h D²)`. -/
def BallEstimate : Prop :=
  ∀ {m : ℕ} (B : Sub m) (G : Set (Vec m)) (N h D : ℝ), 0 < N → 1 ≤ h → 1 ≤ D →
    (m : ℝ) ≤ h * N → ∀ P : Finset (Vec m), (↑P : Set (Vec m)) ⊆ G →
    (∀ z ∈ P, ((dot z z : ℚ) : ℝ) ≤ 4 * N) → Lower G B (Real.log D) →
    Real.log (max 1 (P.card : ℝ)) ≤ c1 * (N / D ^ 2) * Real.log (3 * h * D ^ 2)

/-- The external inputs used so far (part 1). -/
structure Inputs (D : HeightData) : Prop where
  quot_vol : QuotVol D
  ball : BallEstimate

/-- `Vol` depends on `G` only through `G ∩ X`. -/
theorem Vol.congr {G G' : Set (Vec m)} {X : Sub m} {t : ℝ}
    (h : G ∩ (X : Set (Vec m)) = G' ∩ (X : Set (Vec m))) (hv : Vol G X t) : Vol G' X t := by
  obtain ⟨b, h1, h2, h3, h4⟩ := hv
  exact ⟨b, h1, h2, h3.trans h, h4⟩

end LocalCount.L4Plus
