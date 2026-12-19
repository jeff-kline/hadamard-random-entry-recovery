import Mathlib

/-!
# Largest-fibre lemma

For a nonempty finite family `F` and a map `f`, some nonempty subfamily `G ⊆ F` on which `f` is
constant satisfies `|F| ≤ |f(F)| |G|`, hence `ℒ(F) ≤ ℒ(f F) + ℒ(G)` with `ℒ = log max(1, ·)`.
-/

open Finset

noncomputable section

namespace LocalCount.L4

/-- Log size `ℒ(F) = log max(1, |F|)`. -/
def logc {α : Type*} (F : Finset α) : ℝ := Real.log (max 1 (F.card : ℝ))

lemma logc_nonneg {α : Type*} (F : Finset α) : 0 ≤ logc F :=
  Real.log_nonneg (le_max_left _ _)

lemma logc_of_nonempty {α : Type*} {F : Finset α} (hF : F.Nonempty) :
    logc F = Real.log (F.card : ℝ) := by
  unfold logc
  have : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hF
  rw [max_eq_right this]

lemma logc_le_of_card_le {α : Type*} {F : Finset α} {N : ℝ} (h : (F.card : ℝ) ≤ N)
    (hN : 1 ≤ N) : logc F ≤ Real.log N := by
  unfold logc
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hN h)

lemma logc_mono {α : Type*} {F G : Finset α} (h : F ⊆ G) : logc F ≤ logc G := by
  unfold logc
  have : (F.card : ℝ) ≤ G.card := by exact_mod_cast Finset.card_le_card h
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le_max le_rfl this)

lemma logc_image_le {α β : Type*} [DecidableEq β] (F : Finset α) (f : α → β) :
    logc (F.image f) ≤ logc F := by
  unfold logc
  have : ((F.image f).card : ℝ) ≤ F.card := by exact_mod_cast Finset.card_image_le
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le_max le_rfl this)

lemma logc_image_inj {α β : Type*} [DecidableEq β] (F : Finset α) {f : α → β}
    (hf : Function.Injective f) : logc (F.image f) = logc F := by
  unfold logc
  rw [Finset.card_image_of_injective _ hf]

/-- The largest fibre. -/
lemma exists_fibre {α β : Type*} [DecidableEq β] (F : Finset α) (hF : F.Nonempty) (f : α → β) :
    ∃ G : Finset α, G ⊆ F ∧ G.Nonempty ∧ (∀ x ∈ G, ∀ y ∈ G, f x = f y) ∧
      F.card ≤ (F.image f).card * G.card := by
  have hne : (F.image f).Nonempty := hF.image f
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (F.image f)
    (fun a => (F.filter fun x => f x = a).card) hne
  refine ⟨F.filter fun x => f x = a, Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
    exact ⟨x, Finset.mem_filter.mpr ⟨hx, hxa⟩⟩
  · intro x hx y hy
    rw [Finset.mem_filter] at hx hy
    rw [hx.2, hy.2]
  · calc F.card = ∑ b ∈ F.image f, (F.filter fun x => f x = b).card :=
          (by first
            | exact Finset.card_eq_sum_card_image f F
            | exact Finset.card_eq_sum_card_fiberwise (fun x hx => Finset.mem_image_of_mem f hx))
      _ ≤ ∑ b ∈ F.image f, (F.filter fun x => f x = a).card :=
          Finset.sum_le_sum (fun b hb => hmax b hb)
      _ = (F.image f).card * (F.filter fun x => f x = a).card := by
          rw [Finset.sum_const, smul_eq_mul]

/-- **Largest-fibre lemma.** `ℒ(F) ≤ ℒ(f F) + ℒ(G)` for a largest fibre `G`. -/
lemma fibre_log {α β : Type*} [DecidableEq β] (F : Finset α) (hF : F.Nonempty) (f : α → β) :
    ∃ G : Finset α, G ⊆ F ∧ G.Nonempty ∧ (∀ x ∈ G, ∀ y ∈ G, f x = f y) ∧
      logc F ≤ logc (F.image f) + logc G := by
  obtain ⟨G, hGF, hGne, hconst, hcard⟩ := exists_fibre F hF f
  refine ⟨G, hGF, hGne, hconst, ?_⟩
  have h1 : (1 : ℝ) ≤ (F.image f).card := by
    exact_mod_cast Finset.card_pos.mpr (hF.image f)
  have h2 : (1 : ℝ) ≤ G.card := by exact_mod_cast Finset.card_pos.mpr hGne
  have h3 : (F.card : ℝ) ≤ (F.image f).card * G.card := by exact_mod_cast hcard
  have h4 : (1 : ℝ) ≤ F.card := by exact_mod_cast Finset.card_pos.mpr hF
  rw [logc_of_nonempty hF, logc_of_nonempty (hF.image f), logc_of_nonempty hGne,
    ← Real.log_mul (by linarith) (by linarith)]
  exact Real.log_le_log (by linarith) h3

end LocalCount.L4
