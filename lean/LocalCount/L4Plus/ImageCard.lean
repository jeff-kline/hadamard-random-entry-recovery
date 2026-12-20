import LocalCount.L4Plus.ProjOrth

/-!
# L4+ package B: finite images

Two maps on a finite set with the same equality relation have equal image cardinalities. Applied to
`Submodule.mkQ X` and the two orthogonal projections, this gives the identifications used by
`LatticeFacts.quot_count` and `LatticeFacts.cheap_classes`:

| count | map on an integer vector `y` | kernel on differences |
|---|---|---|
| `quot_count` | `q_U (y - y₀)` | `U` |
| `cheap_classes` | `p_U y` | `U^⊥` |
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4Plus.Proj

open LocalCount.Level

variable {m : ℕ}

/-- Two maps on `F` with the same equality relation have images of equal cardinality. -/
theorem card_image_eq_of_rel {α β γ : Type*} [DecidableEq β] [DecidableEq γ] (F : Finset α)
    (f : α → β) (g : α → γ) (h : ∀ a ∈ F, ∀ b ∈ F, f a = f b ↔ g a = g b) :
    (F.image f).card = (F.image g).card := by
  refine Finset.card_bij (fun b hb => g (Classical.choose (Finset.mem_image.1 hb))) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_image_of_mem g (Classical.choose_spec (Finset.mem_image.1 hb)).1
  · intro b₁ hb₁ b₂ hb₂ hEq
    obtain ⟨h1F, h1⟩ := Classical.choose_spec (Finset.mem_image.1 hb₁)
    obtain ⟨h2F, h2⟩ := Classical.choose_spec (Finset.mem_image.1 hb₂)
    have hEq' : g (Classical.choose (Finset.mem_image.1 hb₁))
        = g (Classical.choose (Finset.mem_image.1 hb₂)) := hEq
    exact h1.symm.trans (((h _ h1F _ h2F).2 hEq').trans h2)
  · intro c hc
    obtain ⟨a, haF, rfl⟩ := Finset.mem_image.1 hc
    have hb : f a ∈ F.image f := Finset.mem_image_of_mem f haF
    refine ⟨f a, hb, ?_⟩
    obtain ⟨h1F, h1⟩ := Classical.choose_spec (Finset.mem_image.1 hb)
    exact (h _ h1F _ haF).1 h1

/-- `classesMod F X` counts the values of `q_X` on `F`. -/
theorem classesMod_eq_card_coproj (F : Finset (IVec m)) (X : Sub m) :
    classesMod F X = (F.image fun y => coprojU X (toVec y)).card := by
  unfold classesMod
  apply card_image_eq_of_rel
  intro a _ b _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq X,
    ← coprojU_eq_zero_iff, map_sub, sub_eq_zero]

/-- `quot_count` row: `classesMod F X` counts the values of `q_X (y - y₀)`; kernel `X`. -/
theorem classesMod_eq_card_coproj_sub (F : Finset (IVec m)) (X : Sub m) (y₀ : IVec m) :
    classesMod F X = (F.image fun y => coprojU X (toVec y - toVec y₀)).card := by
  unfold classesMod
  apply card_image_eq_of_rel
  intro a _ b _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq X,
    ← coprojU_eq_zero_iff, map_sub, map_sub, map_sub, sub_eq_zero, sub_left_inj]

/-- `cheap_classes` row: `classesMod F (X^⊥)` counts the values of `p_X y`; kernel `X^⊥`. -/
theorem classesMod_orth_eq_card_proj (F : Finset (IVec m)) (X : Sub m) :
    classesMod F (orth X) = (F.image fun y => projU X (toVec y)).card := by
  unfold classesMod
  apply card_image_eq_of_rel
  intro a _ b _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq (orth X),
    ← projU_eq_zero_iff, map_sub, sub_eq_zero]

end LocalCount.L4Plus.Proj

#print axioms LocalCount.L4Plus.Proj.classesMod_orth_eq_card_proj
#print axioms LocalCount.L4Plus.Proj.classesMod_eq_card_coproj_sub
