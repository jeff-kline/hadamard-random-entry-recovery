import Mathlib

/-!
# Definitions

Objects of "A Hadamard matrix is determined by a vanishing fraction of its entries".

A sign matrix is a function `Fin n → Fin n → Bool`; `true` stands for the entry `+1` and `false`
for `-1`. All counts are labelled: rows and columns are never permuted or negated before counting.
Logarithms are natural (`Real.log`).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount

/-- An `n × n` sign matrix (`true` = `+1`, `false` = `-1`). -/
abbrev SignMatrix (n : ℕ) := Fin n → Fin n → Bool

/-- The cells of an `n × n` array. -/
abbrev Cell (n : ℕ) := Fin n × Fin n

/-- The sign `±1` of a Boolean entry. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

/-- `H` is a Hadamard matrix: `H Hᵀ = n I`. -/
def IsHadamard {n : ℕ} (H : SignMatrix n) : Prop :=
  ∀ i j : Fin n, (∑ k, sgn (H i k) * sgn (H j k)) = if i = j then (n : ℤ) else 0

/-- The set `𝓗_n` of (labelled) Hadamard matrices of order `n`. -/
def hadamards (n : ℕ) : Finset (SignMatrix n) := univ.filter IsHadamard

/-- Hamming distance: the number of cells where `H` and `Y` differ. -/
def hdist {n : ℕ} (H Y : SignMatrix n) : ℕ :=
  (univ.filter fun p : Cell n => H p.1 p.2 ≠ Y p.1 p.2).card

/-- `N_H(d)`: the number of Hadamard matrices that differ from the sign matrix `H` in at most
`d` entries. The center `H` need not be Hadamard. -/
def localCount {n : ℕ} (H : SignMatrix n) (d : ℕ) : ℕ :=
  ((hadamards n).filter fun Y => hdist H Y ≤ d).card

/-- `X` and `Y` agree on every cell of `M`. -/
def AgreeOn {n : ℕ} (M : Finset (Cell n)) (X Y : SignMatrix n) : Prop :=
  ∀ p ∈ M, X p.1 p.2 = Y p.1 p.2

/-- The scale `N_n = n² / log n`. -/
def Nscale (n : ℕ) : ℝ := (n : ℝ) ^ 2 / Real.log n

/-- Theorem 1.2 (local count) with constant `C`: for every `n ≥ 2`, every `n × n` sign matrix `H`
and every `n ≤ d ≤ n²`, `log max(1, N_H(d)) ≤ C d / log n`. -/
def LocalCountBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
    Real.log (max 1 (localCount H d : ℝ)) ≤ C * d / Real.log n

/-- Masks of exactly `s` cells (a uniformly random such mask is the first sampling model of
Theorem 1.1) on which some Hadamard matrix other than `H` agrees with `H`. -/
def badMasks {n : ℕ} (H : SignMatrix n) (s : ℕ) : Finset (Finset (Cell n)) :=
  (powersetCard s (univ : Finset (Cell n))).filter fun M =>
    ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y

/-- The class of `X` in `F` given the entries on `M`: members of `F` agreeing with `X` on `M`. -/
def cls {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (X : SignMatrix n) :
    Finset (SignMatrix n) :=
  F.filter fun Y => AgreeOn M X Y

/-- Bayes error mass at cell `c` given the entries on `M`, summed over `X ∈ F`: each member
contributes `min(#plus, #minus) / #class` for its class. Divided by `|F|` this is the least
possible probability of error when predicting the entry at `c` of a uniform `X ∈ F` from
`X` restricted to `M`. -/
def errMass {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (c : Cell n) : ℝ :=
  ∑ X ∈ F,
    (min ((cls F M X).filter fun Y => Y c.1 c.2 = true).card
         ((cls F M X).filter fun Y => Y c.1 c.2 = false).card : ℝ) / (cls F M X).card

/-- `e_b` of Corollary 1.5: reveal a uniform `X ∈ F` on a uniformly random set `M` of `b` cells;
`e_b` is the least possible probability of error, averaged over a uniformly random unrevealed
cell, when predicting the entry there from `(M, X|_M)`. Meaningful for `b < n²`. -/
def predErr {n : ℕ} (F : Finset (SignMatrix n)) (b : ℕ) : ℝ :=
  (∑ M ∈ powersetCard b (univ : Finset (Cell n)), ∑ c ∈ univ \ M, errMass F M c) /
    ((F.card : ℝ) * (Nat.choose (n ^ 2) b : ℝ) * ((n : ℝ) ^ 2 - b))

/-- A law on masks: a probability weight on sets of cells, supported on sets of at most `b`
cells. It is independent of the target by construction (it does not depend on `X`). -/
structure MaskLaw (n b : ℕ) where
  w : Finset (Cell n) → ℝ
  nonneg : ∀ M, 0 ≤ w M
  sum_one : ∑ M, w M = 1
  support : ∀ M, w M ≠ 0 → M.card ≤ b

/-- Probability mass (times `|F|`) of the event that the class of a uniform `X ∈ F` given `M`
has at most `B` members, under the mask law `μ`. -/
def smallClassMass {n b : ℕ} (μ : MaskLaw n b) (F : Finset (SignMatrix n)) (B : ℝ) : ℝ :=
  ∑ M, μ.w M * ((F.filter fun X => ((cls F M X).card : ℝ) ≤ B).card : ℝ)

end LocalCount
