import LocalCount.Level.Defs

/-!
# Proposition 3.1, Hk bound: dimension drops and a pigeonhole lemma (round 16)

`drop V U = dim V - dim (V ∩ U^⊥)` is the paper's `dim π_U V` (the projection is replaced by the
quotient by `orth U`).  Facts: subadditivity over sums of subspaces, the drop of a subspace
meeting `U^⊥` trivially, and a largest-fibre pigeonhole lemma.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable {m : ℕ}

/-- `dim π_U V`, as `dim V - dim (V ∩ U^⊥)`. -/
def drop (V U : Sub m) : ℕ := dim V - dim (V ⊓ orth U)

lemma mem_orth {U : Sub m} {v : Vec m} : v ∈ orth U ↔ ∀ u ∈ U, dotLin u v = 0 := by
  simp [orth, Submodule.mem_iInf, LinearMap.mem_ker]

lemma dotLin_apply (u v : Vec m) : dotLin u v = ∑ i, u i * v i := by
  first | (simp [dotLin, LinearMap.sum_apply]) | (simp [dotLin])

lemma dotLin_self (v : Vec m) : dotLin v v = ∑ i, v i * v i := dotLin_apply v v

lemma dim_le_m (V : Sub m) : dim V ≤ m := by
  have h : Module.finrank ℚ V ≤ Module.finrank ℚ (Vec m) := Submodule.finrank_le V
  have h2 : Module.finrank ℚ (Vec m) = m := by simp
  unfold dim
  omega

lemma orth_inf_self (U : Sub m) : U ⊓ orth U = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_inf] at hv
  obtain ⟨hU, hO⟩ := hv
  have h0 : dotLin v v = 0 := mem_orth.1 hO v hU
  rw [dotLin_self] at h0
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), v i * v i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).1 h0
  rw [Submodule.mem_bot]
  funext i
  exact mul_self_eq_zero.1 (h1 i (Finset.mem_univ i))

lemma dim_mono' {A B : Sub m} (h : A ≤ B) : dim A ≤ dim B := Submodule.finrank_mono h

lemma dim_sup_add_inf (A B : Sub m) : dim (A ⊔ B) + dim (A ⊓ B) = dim A + dim B :=
  Submodule.finrank_sup_add_finrank_inf_eq A B

lemma dim_bot' : dim (⊥ : Sub m) = 0 := finrank_bot ℚ (Vec m)

lemma drop_bot (U : Sub m) : drop ⊥ U = 0 := by
  unfold drop
  rw [dim_bot']
  simp

lemma drop_add_dim (V U : Sub m) : dim (V ⊓ orth U) + drop V U = dim V := by
  unfold drop
  have : dim (V ⊓ orth U) ≤ dim V := dim_mono' inf_le_left
  omega

lemma drop_le_dim (V U : Sub m) : drop V U ≤ dim V := by
  unfold drop; omega

lemma drop_mono_le {V V' : Sub m} (h : V' ≤ V) (U : Sub m) :
    drop V' U ≤ dim V := by
  have := drop_le_dim V' U
  have := dim_mono' h
  omega

/-- Subadditivity of `drop` over a sum of two subspaces. -/
lemma drop_sup (X1 X2 U : Sub m) : drop (X1 ⊔ X2) U ≤ drop X1 U + drop X2 U := by
  have h1 := dim_sup_add_inf X1 X2
  have h2 := dim_sup_add_inf (X1 ⊓ orth U) (X2 ⊓ orth U)
  have h3 : dim ((X1 ⊓ orth U) ⊔ (X2 ⊓ orth U)) ≤ dim ((X1 ⊔ X2) ⊓ orth U) :=
    dim_mono' (sup_le (le_inf (inf_le_left.trans le_sup_left) inf_le_right)
      (le_inf (inf_le_left.trans le_sup_right) inf_le_right))
  have h4 : dim ((X1 ⊓ orth U) ⊓ (X2 ⊓ orth U)) ≤ dim (X1 ⊓ X2) :=
    dim_mono' (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have h5 : dim (X1 ⊓ orth U) ≤ dim X1 := dim_mono' inf_le_left
  have h6 : dim (X2 ⊓ orth U) ≤ dim X2 := dim_mono' inf_le_left
  have h7 : dim ((X1 ⊔ X2) ⊓ orth U) ≤ dim (X1 ⊔ X2) := dim_mono' inf_le_left
  unfold drop
  omega

lemma drop_finsup {ι : Type*} (s : Finset ι) (V : ι → Sub m) (U : Sub m) :
    drop (s.sup V) U ≤ ∑ ℓ ∈ s, drop (V ℓ) U := by
  induction s using Finset.induction_on with
  | empty => simp [drop_bot]
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (drop_sup _ _ U).trans (Nat.add_le_add_left ih _)

/-- A subspace meeting `U^⊥` trivially inside `X` has dimension at most `drop X U`. -/
lemma dim_le_drop {Y X U : Sub m} (hYX : Y ≤ X) (hYO : Y ⊓ orth U = ⊥) :
    dim Y ≤ drop X U := by
  have h1 := dim_sup_add_inf Y (X ⊓ orth U)
  have h2 : Y ⊓ (X ⊓ orth U) ≤ ⊥ := by
    rw [← hYO]
    exact le_inf inf_le_left (inf_le_right.trans inf_le_right)
  have h3 : dim (Y ⊓ (X ⊓ orth U)) ≤ 0 := by
    have := dim_mono' h2
    rw [dim_bot'] at this
    exact this
  have h4 : dim (Y ⊔ (X ⊓ orth U)) ≤ dim X := dim_mono' (sup_le hYX inf_le_left)
  unfold drop
  omega

/-- Pigeonhole: some fibre of `f` over `T` holds at least a `1/|T|` share of `s`. -/
lemma exists_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ a ∈ s, f a ∈ T) (hs : s.Nonempty) :
    ∃ b ∈ T, s.card ≤ T.card * (s.filter (fun a => f a = b)).card := by
  by_contra hcon
  push_neg at hcon
  have hT : T.Nonempty := ⟨f hs.choose, hf _ hs.choose_spec⟩
  have h1 : s.card = ∑ b ∈ T, (s.filter (fun a => f a = b)).card :=
    Finset.card_eq_sum_card_fiberwise hf
  have h2 : ∑ b ∈ T, T.card * (s.filter (fun a => f a = b)).card < ∑ _b ∈ T, s.card :=
    Finset.sum_lt_sum_of_nonempty hT hcon
  rw [← Finset.mul_sum, ← h1, Finset.sum_const, smul_eq_mul] at h2
  exact lt_irrefl _ h2

end LocalCount.Level
