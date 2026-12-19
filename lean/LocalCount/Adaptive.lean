import LocalCount.Defs

/-!
# Adaptive identification (Theorem 1.9, Corollary 1.10), statements only

A *deterministic adaptive strategy* over a finite coordinate type `ι` queries, in each round, a
finite set `Q` of coordinates of an unknown word `x : ι → Bool`; the rest of the strategy may depend
only on the answers on `Q`. When it stops it names a word. Its cost on `x` is the total number of
coordinates queried along the path of `x` (with multiplicity, an upper bound for distinct queries);
its number of rounds on `x` is the number of `ask` nodes on that path.

A binary code of length `ℓ = card ι` is a finite set `X` of words with `|X| ≥ 2`; distances are
Hamming distances (`hammingDist`). The paper's `Δ` is the minimum distance of `X`; here `Δ` is any
lower bound for it with `Δ ≥ 1`, which only weakens the round bound, and equals the paper's when
`Δ` is the minimum distance. For `1 ≤ Δ ≤ ℓ` (forced by the hypotheses), `Nat.log 2 (ℓ / Δ) = ⌊log₂(ℓ/Δ)⌋`,
so `Nat.log 2 (ℓ / Δ) + 2 = h + 1`.

Corollary 1.10 is conditional on Theorem 1.2 (`LocalCountBound C`), like the other `_of_local`
results; its constant may depend on `C`, which is absolute in the paper.
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

/-- A deterministic adaptive strategy over coordinates `ι`. -/
inductive Strategy (ι : Type) : Type
  | done (x : ι → Bool) : Strategy ι
  | ask (Q : Finset ι) (next : (Q → Bool) → Strategy ι) : Strategy ι

namespace Strategy

variable {ι : Type}

/-- The word named by the strategy when the hidden word is `x`. -/
def result : Strategy ι → (ι → Bool) → (ι → Bool)
  | done y, _ => y
  | ask _ next, x => (next fun i => x i.1).result x

/-- Number of coordinates queried along the path of `x` (counted with multiplicity). -/
def cost : Strategy ι → (ι → Bool) → ℕ
  | done _, _ => 0
  | ask Q next, x => Q.card + (next fun i => x i.1).cost x

/-- Number of rounds along the path of `x`. -/
def rounds : Strategy ι → (ι → Bool) → ℕ
  | done _, _ => 0
  | ask _ next, x => 1 + (next fun i => x i.1).rounds x

end Strategy

/-- A sign matrix as a word indexed by cells. -/
def flat {n : ℕ} (H : SignMatrix n) : Cell n → Bool := fun c => H c.1 c.2

/-- **Theorem 1.9 (adaptive identification).** There is an absolute constant `K` such that for every
binary code `X` of length `ℓ` and every `0 < p ≤ 1` with
`∑_{y ∈ X, y ≠ x} (1 - p)^{d(x,y)} ≤ 1/2` for all `x ∈ X`, a deterministic adaptive strategy of cost
at most `K p ℓ` identifies every codeword, in at most `(h + 1)²` rounds,
`h = 1 + ⌊log₂(ℓ/Δ)⌋`. Here `Δ ≥ 1` may be any lower bound for the minimum distance. -/
theorem adaptive_identification :
    ∃ K : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset (ι → Bool)) (p : ℝ) (Δ : ℕ),
      2 ≤ X.card → 0 < p → p ≤ 1 → 1 ≤ Δ →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y) →
      (∀ x ∈ X, ∑ y ∈ X.erase x, (1 - p) ^ hammingDist x y ≤ 1 / 2) →
      ∃ S : Strategy ι, ∀ x ∈ X, S.result x = x ∧
        (S.cost x : ℝ) ≤ K * p * Fintype.card ι ∧
        S.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 := by
  sorry

/-- **Corollary 1.10 (adaptive identification of Hadamard matrices)**, conditional on Theorem 1.2
with constant `C`. There is a constant `K'` such that for every `n ≥ 2` with `𝓗_n ≠ ∅`, a
deterministic adaptive strategy identifies every member of `𝓗_n` with at most `K' n² / log n` entry
queries, in at most `K' (log n)²` rounds. -/
theorem adaptive_hadamard_of_local {C : ℝ} (hC : LocalCountBound C) :
    ∃ K' : ℝ, ∀ n : ℕ, 2 ≤ n → (hadamards n).Nonempty →
      ∃ S : Strategy (Cell n), ∀ H ∈ hadamards n, S.result (flat H) = flat H ∧
        (S.cost (flat H) : ℝ) ≤ K' * (n : ℝ) ^ 2 / Real.log n ∧
        (S.rounds (flat H) : ℝ) ≤ K' * Real.log n ^ 2 := by
  sorry

end LocalCount.Adaptive
