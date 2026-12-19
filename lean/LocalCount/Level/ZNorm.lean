import LocalCount.Level.Defs
import LocalCount.Level.EntropyBounds

/-!
# The `ℓ¹` side condition on the summands of `𝒵(𝒞)` (round 13, target 1)

The summands of `𝒵(𝒞)` are `0` and the change vectors `(x - h_i)/2` with `x ∈ 𝒞_i ⊆ 𝒦_i(S)`, so
their entries lie in `{0, ±1}` and their support has size at most `dist(x, h_i) ≤ u`.

* `l1_Zset_le` : `‖z‖₁ ≤ u` for every `z ∈ 𝒵(𝒞)` when `𝒞_i ⊆ 𝒦_i(S)` for `i ∉ S`.
  This is the hypothesis `hZ` of `cost5`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable {m t : ℕ}

lemma natAbs_chg_le (a b : ℤ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ((a - b) / 2).natAbs ≤ if a ≠ b then 1 else 0 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | decide | norm_num | simp

lemma l1_chg_le_idist (x h : IVec m) (hx : IsSign x) (hh : IsSign h) :
    Entropy.l1 (chg x h) ≤ idist x h := by
  unfold Entropy.l1 idist
  rw [Finset.card_filter]
  exact Finset.sum_le_sum fun k _ => natAbs_chg_le _ _ (hx k) (hh k)

/-- **`ℓ¹` bound for the summands of `𝒵(𝒞)`.** -/
theorem l1_Zset_le (P : RowProblem m t) (S : Finset (Fin t)) (aS : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P aS S i) :
    ∀ z ∈ Zset P S C, Entropy.l1 z ≤ P.u := by
  intro z hz
  unfold Zset at hz
  rw [Finset.mem_insert] at hz
  rcases hz with hz | hz
  · rw [hz]
    simp [Entropy.l1]
  · rw [Finset.mem_biUnion] at hz
    obtain ⟨i, hi, hz⟩ := hz
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    have hi' : i ∉ S := (Finset.mem_filter.mp hi).2
    have hxK := hC i hi' hx
    unfold K at hxK
    rw [Finset.mem_filter] at hxK
    have hsign : IsSign x := by
      have h1 := hxK.1
      unfold signVecs at h1
      rw [Fintype.mem_piFinset] at h1
      show ∀ k, x k = 1 ∨ x k = -1
      intro k
      simpa using h1 k
    rw [← hxz]
    exact (l1_chg_le_idist x (P.h i) hsign (P.h_sign i)).trans hxK.2.1

end LocalCount.Level
