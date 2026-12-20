import LocalCount.L4Plus.QuotCount
import LocalCount.L4Plus.CheapClasses

/-!
# L4+ package E: assembling `LatticeFacts`

* The two duplicate definitions of `Vol`, `Lower`, `Lam` (package C in `LocalCount.L4Plus`, package D2
  in `LocalCount.L4Plus.D2`) are shown equal.
* `AllInputs` packages exactly the height data `D` and the four explicit inputs: the quotient
  volume identity, the ball estimate, the dual volume identity and the catalogue estimate.
* `toLatticeFacts` fills every field of `LocalCount.Level.LatticeFacts` from proved lemmas.

Imports only packages A, B, D1, C, D2 (no L4, L3, `Level/Statements` or Blackthorn).
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section
open Classical

namespace LocalCount.L4Plus

variable {m : ℕ}

/-! ## Unifying the duplicate definitions -/

/-- Package D2's `Vol` is package C's `Vol`. -/
theorem D2_Vol_eq (G : Set (Vec m)) (X : Sub m) (t : ℝ) : D2.Vol G X t ↔ Vol G X t := Iff.rfl

/-- Package D2's `Lower` is package C's `Lower`. -/
theorem D2_Lower_eq (G : Set (Vec m)) (B : Sub m) (a : ℝ) : D2.Lower G B a ↔ Lower G B a :=
  Iff.rfl

/-- The same statements as equalities of predicates (definitional). -/
theorem D2_Vol_eq' : (D2.Vol : Set (Vec m) → Sub m → ℝ → Prop) = Vol := rfl

theorem D2_Lower_eq' : (D2.Lower : Set (Vec m) → Sub m → ℝ → Prop) = Lower := rfl

/-- Package D2's `Λ(X) = {v ∈ X | every coordinate is an integer}` equals package C's
`Λ(V) = {y ∈ V | y = toVec z for some integer vector z}`. -/
theorem D2_Lam_eq (V : Sub m) : D2.Lam V = Lam V := by
  ext v
  constructor
  · rintro ⟨hv, h⟩
    choose z hz using h
    exact ⟨hv, z, funext fun i => (hz i).symm⟩
  · rintro ⟨hv, z, rfl⟩
    exact ⟨hv, fun i => ⟨z i, rfl⟩⟩

/-! ## The packaged inputs -/

/-- Exactly the height data `D` and the four explicit lattice inputs. -/
structure AllInputs where
  D : HeightData
  quot_vol : QuotVol D
  ball : BallEstimate
  dual_vol : D2.DualVolIdentity D
  catalogue : D2.CatalogueEstimate

/-- Package C's `Inputs D` for the height data of `b`. -/
def AllInputs.toInputs (b : AllInputs) : Inputs b.D := ⟨b.quot_vol, b.ball⟩

/-! ## The assembly -/

/-- Every field of `LatticeFacts` filled from proved lemmas and the packaged inputs. -/
def toLatticeFacts (b : AllInputs) : LatticeFacts where
  ldet := fun {m} V => b.D.ld V
  ldet_bot := fun {m} => b.D.ldet_bot
  ldet_nonneg := fun {m} V => b.D.ldet_nonneg V
  ldet_coord := fun {m} V J => b.D.ldet_coord V J
  Phi := fun {m} R W => b.D.Phi R W
  U := fun {m} R W => b.D.U R W
  Phi_le := fun {m} R hR W V hV => b.D.Phi_le R hR W V hV
  U_le := fun {m} R hR W => b.D.U_le R hR W
  pot_U := fun {m} R hR W => b.D.pot_U R hR W
  U_largest := fun {m} R hR W V hV hP => b.D.U_largest R hR W V hV hP
  U_mono := fun {m} R hR W' W h => b.D.U_mono R hR W' W h
  quot_count := fun {m} => quot_count b.D b.toInputs
  m0 := 3
  Cnu := 10000000
  cheap_classes := fun {m} => D2.cheap_classes b.D b.dual_vol b.catalogue

/-! ## Projection lemmas: the fields are not filled vacuously -/

theorem toLatticeFacts_ldet (b : AllInputs) (V : Sub m) :
    (toLatticeFacts b).ldet V = b.D.ld V := rfl

theorem toLatticeFacts_Phi (b : AllInputs) (R : ℝ) (W : Sub m) :
    (toLatticeFacts b).Phi R W = b.D.Phi R W := rfl

theorem toLatticeFacts_U (b : AllInputs) (R : ℝ) (W : Sub m) :
    (toLatticeFacts b).U R W = b.D.U R W := rfl

theorem toLatticeFacts_m0 (b : AllInputs) : (toLatticeFacts b).m0 = 3 := rfl

theorem toLatticeFacts_Cnu (b : AllInputs) : (toLatticeFacts b).Cnu = 10000000 := rfl

theorem toLatticeFacts_ldet_eq (b : AllInputs) (V : Sub m) :
    (toLatticeFacts b).ldet V = Real.log (b.D.H V) / 2 := rfl

theorem toLatticeFacts_Cheap (b : AllInputs) (R : ℝ) (W : Sub m) (x : IVec m) :
    Cheap (toLatticeFacts b) R W x ↔ CheapWith b.D.Phi b.D.U R W x := Iff.rfl

/-! ## Regression tests, as theorems about `toLatticeFacts b` -/

/-- At `R = 1` the largest minimizer inside a coordinate subspace is the subspace. -/
theorem toLatticeFacts_U_one_E (b : AllInputs) (J : Finset (Fin m)) :
    (toLatticeFacts b).U 1 (E J) = E J := b.D.U_one_E J

/-- Ambient dimension zero. -/
theorem toLatticeFacts_U_one_E_zero (b : AllInputs) (J : Finset (Fin 0)) :
    (toLatticeFacts b).U 1 (E J) = E J := b.D.U_one_E_zero J

theorem classesMod_empty (X : Sub m) : classesMod (∅ : Finset (IVec m)) X = 0 := by
  simp [classesMod]

/-- `quot_count` with empty `F`: the hypotheses on `F` are vacuous, the left side is `0`. -/
theorem toLatticeFacts_quot_count_empty (b : AllInputs) (R : ℝ) (hR : 1 ≤ R) (S : Sub m)
    (r : ℝ) (h1 : 1 ≤ r ^ 2) (h2 : r ^ 2 ≤ m) :
    (classesMod (∅ : Finset (IVec m)) ((toLatticeFacts b).U R S) : ℝ) = 0 ∧
    (classesMod (∅ : Finset (IVec m)) ((toLatticeFacts b).U R S) : ℝ) ≤
      Real.exp (c1 * (r ^ 2 / R ^ 2) * Real.log (3 * m * R ^ 2 / r ^ 2)) :=
  ⟨by rw [classesMod_empty, Nat.cast_zero],
   (toLatticeFacts b).quot_count R hR S ∅ r h1 h2 (by simp) (by simp)⟩

/-- `quot_count` with negative `r`: the field applies, and the bound agrees with the one at `-r`. -/
theorem toLatticeFacts_quot_count_neg (b : AllInputs) (R : ℝ) (hR : 1 ≤ R) (S : Sub m)
    (F : Finset (IVec m)) (r : ℝ) (_hr : r < 0) (h1 : 1 ≤ r ^ 2) (h2 : r ^ 2 ≤ m)
    (hF : ∀ y ∈ F, (normSq y : ℝ) ≤ r ^ 2)
    (hS : ∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ S) :
    (classesMod F ((toLatticeFacts b).U R S) : ℝ) ≤
      Real.exp (c1 * ((-r) ^ 2 / R ^ 2) * Real.log (3 * m * R ^ 2 / (-r) ^ 2)) := by
  have h := (toLatticeFacts b).quot_count R hR S F r h1 h2 hF hS
  rwa [neg_sq]

end LocalCount.L4Plus
