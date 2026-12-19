import LocalCount.Level.Defs
import LocalCount.L4Plus.Height
import LocalCount.L4Plus.Minimizer
import LocalCount.L4Plus.ProjOrth
import LocalCount.L4Plus.DualBound

/-!
# L4+ package D2, part 1: the explicit dual inputs

`Vol`, `Lower`, the dual volume identity and the catalogue estimate (plan section 3). No field mentions
`classesMod`, `CheapWith`, anchors or Hadamard matrices.  Lattices are sets of rational vectors, and
`Vol G X t` compares the carrier `G ∩ X` with the integer span of a rational basis of `X`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section

namespace LocalCount.L4Plus.D2

variable {m : ℕ}

/-- `Λ(X) = X ∩ ℤ^m`, as a set of rational vectors. -/
def Lam (X : Sub m) : Set (Vec m) := {v | v ∈ X ∧ ∀ i, ∃ n : ℤ, v i = n}

/-- `A(V) = {z ∈ V : ⟨z,b⟩ ∈ ℤ for all b ∈ Λ(V)}`, the unscaled dual of `Λ(V)` in its span. -/
def Adual (V : Sub m) : Set (Vec m) := {z | z ∈ V ∧ ∀ b ∈ Lam V, ∃ n : ℤ, dot z b = n}

/-- `Vol G X t`: a `ℚ`-basis of `X` (`dim X` independent rational vectors with `ℚ`-span `X`)
whose `ℤ`-span is exactly `G ∩ X` and whose Gram determinant, cast to `ℝ`, is `exp (2 t)`. -/
def Vol (G : Set (Vec m)) (X : Sub m) (t : ℝ) : Prop :=
  ∃ b : Fin (dim X) → Vec m, LinearIndependent ℚ b ∧
    Submodule.span ℚ (Set.range b) = X ∧
    ((Submodule.span ℤ (Set.range b) : Submodule ℤ (Vec m)) : Set (Vec m)) = G ∩ (X : Set (Vec m)) ∧
    (((Matrix.of fun i j => dot (b i) (b j)).det : ℚ) : ℝ) = Real.exp (2 * t)

/-- `Lower G B a`: `G ⊆ B` and every rational `X ≤ B` has a log covolume `t ≥ (dim X) a`. -/
def Lower (G : Set (Vec m)) (B : Sub m) (a : ℝ) : Prop :=
  G ⊆ (B : Set (Vec m)) ∧ ∀ X : Sub m, X ≤ B → ∃ t : ℝ, Vol G X t ∧ (dim X : ℝ) * a ≤ t

/-- **Dual volume identity** (input): for `T ≤ V`, `Vol (A V) (V ∩ T^⊥) (d T - d V)`,
where `d = D.ld` is the log determinant of the height `D`. -/
def DualVolIdentity (D : HeightData) : Prop :=
  ∀ {m : ℕ} (T V : Sub m), T ≤ V → Vol (Adual V) (V ⊓ orth T) (D.ld T - D.ld V)

/-- **Catalogue estimate** (input), with the explicit `dualBound`. -/
def CatalogueEstimate : Prop :=
  ∀ (m : ℕ), 3 ≤ m → ∀ (R : ℝ), 1 < R → ∀ (k : ℕ), 1 ≤ k → ∀ (w : ℝ), 0 ≤ w →
    ∀ (B : Sub m) (G : Set (Vec m)), Lower G B (-Real.log R) →
    ∀ P : Finset (Vec m), (∀ z ∈ P, z ∈ G ∧ dot z z ≤ (m : ℚ)) →
      (∀ z ∈ P, ∃ X : Sub m, X ≤ B ∧ ∃ t : ℝ,
        z ∈ X ∧ dim X < k ∧ Vol G X t ∧ t + (dim X : ℝ) * Real.log R ≤ w) →
      (P.card : ℝ) ≤ dualBound m k w R

end LocalCount.L4Plus.D2
