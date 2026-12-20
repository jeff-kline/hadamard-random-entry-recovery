import Mathlib

/-!
# A generic Gibbs-type inequality (counting form) and class-sum lemmas
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma sum_inv_fiber {α β : Type*} [DecidableEq β] (F : Finset α) (ℓ : α → β) :
    ∑ x ∈ F, (1 : ℝ) / ((F.filter fun y => ℓ y = ℓ x).card : ℝ) = ((F.image ℓ).card : ℝ) := by
  have hmaps : ∀ x ∈ F, ℓ x ∈ F.image ℓ := fun x hx => Finset.mem_image_of_mem ℓ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
  have hfib : ∀ x ∈ F.filter (fun x => ℓ x = ℓ x0),
      (F.filter fun y => ℓ y = ℓ x) = F.filter (fun y => ℓ y = ℓ x0) := by
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl (fun x hx => by rw [hfib x hx])]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < (F.filter fun y => ℓ y = ℓ x0).card :=
    Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨hx0, rfl⟩⟩
  have : ((F.filter fun y => ℓ y = ℓ x0).card : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [Nat.cast_one]
  field_simp

/-- **Gibbs-type bound.** If the class of `x` (members with the same label) has `log` size at
most `g x` for every `x ∈ F`, then `log |F| ≤ log k + (1/|F|) ∑ g`, `k` the number of labels. -/
theorem gibbs {α β : Type*} [DecidableEq β] (F : Finset α) (hF : F.Nonempty) (ℓ : α → β) (g : α → ℝ)
    (hg : ∀ x ∈ F, Real.log ((F.filter fun y => ℓ y = ℓ x).card : ℝ) ≤ g x) :
    Real.log (F.card : ℝ) ≤ Real.log ((F.image ℓ).card : ℝ) + (∑ x ∈ F, g x) / (F.card : ℝ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (F.card : ℝ) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = ((F.image ℓ).card : ℝ) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : α → ℝ, ∀ x, f x = ((F.filter fun y => ℓ y = ℓ x).card : ℝ) :=
    ⟨_, fun _ => rfl⟩
  rw [← hm, ← hk]
  have hmpos : 0 < m := by rw [hm]; exact_mod_cast hF.card_pos
  have hkpos : 0 < k := by
    rw [hk]; exact_mod_cast Finset.card_pos.mpr (hF.image ℓ)
  have hfpos : ∀ x ∈ F, 0 < f x := by
    intro x hx
    rw [hf]
    have hpos : 0 < (F.filter fun y => ℓ y = ℓ x).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    exact_mod_cast hpos
  have hg' : ∀ x ∈ F, Real.log (f x) ≤ g x := by
    intro x hx; rw [hf]; exact hg x hx
  have hpt : ∀ x ∈ F, Real.log (m / f x) ≤ Real.log k + m / k * (1 / f x) - 1 := by
    intro x hx
    have hfx := hfpos x hx
    have h1 := Real.log_le_sub_one_of_pos (x := (m / f x) / k) (by positivity)
    rw [Real.log_div (by positivity) hkpos.ne'] at h1
    have e : m / f x / k = m / k * (1 / f x) := by field_simp
    rw [e] at h1
    linarith
  have hinv : ∑ x ∈ F, 1 / f x = k := by
    simp only [hf]
    rw [hk]
    exact sum_inv_fiber F ℓ
  have hsum : ∑ x ∈ F, Real.log (m / f x) ≤ m * Real.log k := by
    calc ∑ x ∈ F, Real.log (m / f x)
        ≤ ∑ x ∈ F, (Real.log k + m / k * (1 / f x) - 1) := Finset.sum_le_sum hpt
      _ = m * Real.log k + m / k * (∑ x ∈ F, 1 / f x) - m := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ← hm]
      _ = m * Real.log k := by
          rw [hinv]
          field_simp
          ring
  have hlog : ∀ x ∈ F, Real.log m = Real.log (f x) + Real.log (m / f x) := by
    intro x hx
    have := hfpos x hx
    rw [Real.log_div hmpos.ne' this.ne']
    ring
  have htot : m * Real.log m ≤ ∑ x ∈ F, g x + m * Real.log k := by
    calc m * Real.log m = ∑ x ∈ F, Real.log m := by
          rw [Finset.sum_const, nsmul_eq_mul, ← hm]
      _ = ∑ x ∈ F, (Real.log (f x) + Real.log (m / f x)) :=
          Finset.sum_congr rfl hlog
      _ = ∑ x ∈ F, Real.log (f x) + ∑ x ∈ F, Real.log (m / f x) := Finset.sum_add_distrib
      _ ≤ ∑ x ∈ F, g x + m * Real.log k := by
          have : ∑ x ∈ F, Real.log (f x) ≤ ∑ x ∈ F, g x := Finset.sum_le_sum hg'
          linarith
  have h3 : (m * Real.log m) / m ≤ (∑ x ∈ F, g x + m * Real.log k) / m :=
    div_le_div_of_nonneg_right htot hmpos.le
  rw [mul_div_cancel_left₀ _ hmpos.ne', add_div, mul_div_cancel_left₀ _ hmpos.ne'] at h3
  linarith

/-- Sums over `F` that agree class by class agree. -/
lemma sum_by_class {α β : Type*} [DecidableEq β] (F : Finset α) (c : α → β) (u v : α → ℝ)
    (h : ∀ x ∈ F, ∑ y ∈ F.filter (fun y => c y = c x), u y =
      ∑ y ∈ F.filter (fun y => c y = c x), v y) :
    ∑ x ∈ F, u x = ∑ x ∈ F, v x := by
  have hmaps : ∀ x ∈ F, c x ∈ F.image c := fun x hx => Finset.mem_image_of_mem c hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps u, ← Finset.sum_fiberwise_of_maps_to hmaps v]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
  exact h x0 hx0

end L1
end LocalCount
