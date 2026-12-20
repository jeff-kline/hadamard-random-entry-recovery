import LocalCount.Defs

/-!
# Adaptive identification: definitions

Pinned definitions for Theorem 1.9 and Corollary 1.10 (moved verbatim from `LocalCount.Adaptive` so that
proof files can import them). See `LocalCount.Adaptive` for the description.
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

end LocalCount.Adaptive
