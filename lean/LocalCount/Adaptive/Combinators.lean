import LocalCount.Adaptive.Defs

/-!
# Strategy combinators (milestone M1)

`Solves V S c r`: on every word of `V` the strategy `S` names the word, with cost at most `c` and
at most `r` rounds.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type}

/-- `S` identifies every word of `V` within cost `c` and `r` rounds. -/
def Solves (V : Finset (ι → Bool)) (S : Strategy ι) (c r : ℕ) : Prop :=
  ∀ x ∈ V, S.result x = x ∧ S.cost x ≤ c ∧ S.rounds x ≤ r

theorem solves_done {V : Finset (ι → Bool)} {y : ι → Bool} (h : ∀ x ∈ V, x = y) :
    Solves V (Strategy.done y) 0 0 := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Strategy.result]; exact (h x hx).symm
  · simp [Strategy.cost]
  · simp [Strategy.rounds]

theorem solves_ask {V : Finset (ι → Bool)} {Q : Finset ι} {S : (Q → Bool) → Strategy ι}
    {c r : ℕ}
    (h : ∀ a : Q → Bool, Solves (V.filter fun x => ∀ i : Q, x i.1 = a i) (S a) c r) :
    Solves V (Strategy.ask Q S) (Q.card + c) (r + 1) := by
  intro x hx
  have hmem : x ∈ V.filter fun x' => ∀ i : Q, x' i.1 = (fun i : Q => x i.1) i :=
    Finset.mem_filter.mpr ⟨hx, fun i => rfl⟩
  obtain ⟨h1, h2, h3⟩ := h (fun i : Q => x i.1) x hmem
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Strategy.result] using h1
  · simp only [Strategy.cost]
    omega
  · simp only [Strategy.rounds]
    omega

theorem Solves.mono_cost {V : Finset (ι → Bool)} {S : Strategy ι} {c c' r : ℕ}
    (h : Solves V S c r) (hc : c ≤ c') : Solves V S c' r :=
  fun x hx => ⟨(h x hx).1, le_trans (h x hx).2.1 hc, (h x hx).2.2⟩

theorem Solves.mono_rounds {V : Finset (ι → Bool)} {S : Strategy ι} {c r r' : ℕ}
    (h : Solves V S c r) (hr : r ≤ r') : Solves V S c r' :=
  fun x hx => ⟨(h x hx).1, (h x hx).2.1, le_trans (h x hx).2.2 hr⟩

theorem Solves.mono_set {V V' : Finset (ι → Bool)} {S : Strategy ι} {c r : ℕ}
    (h : Solves V S c r) (hV : V' ⊆ V) : Solves V' S c r :=
  fun x hx => h x (hV hx)

end LocalCount.Adaptive
