import LocalCount.Level.Defs

/-!
# Proposition 3.1, step 2 (round 15, plan item E6): the round ends at a fixed point, and the true
row survives into the output lists

* `round_bad_empty` : after `t` steps no row is bad.
* `anchor_mem_outLists` : if `A` is a realization, `i ∉ S'` and `A i ∈ C i`, then `A i ∈ 𝒞'_i`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts) {m t : ℕ}

theorem roundStep_of_empty (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S : Finset (Fin t))
    (h : roundBad L a R μ ε S = ∅) : roundStep L a R μ ε S = S := by
  unfold roundStep
  rw [dif_neg (by rw [h]; simp)]

theorem roundStep_card (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S : Finset (Fin t))
    (h : (roundBad L a R μ ε S).Nonempty) :
    (roundStep L a R μ ε S).card = S.card + 1 := by
  unfold roundStep
  rw [dif_pos h]
  have hmem := Finset.min'_mem _ h
  have hnot : (roundBad L a R μ ε S).min' h ∉ S := by
    unfold roundBad at hmem
    exact (Finset.mem_filter.mp hmem).2.1
  rw [Finset.card_insert_eq_ite, if_neg hnot]

theorem round_bad_empty (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S₀ : Finset (Fin t)) :
    roundBad L a R μ ε (round L a R μ ε S₀) = ∅ := by
  have key : ∀ n : ℕ, roundBad L a R μ ε ((roundStep L a R μ ε)^[n] S₀) = ∅ ∨
      n ≤ ((roundStep L a R μ ε)^[n] S₀).card := by
    intro n
    induction n with
    | zero => right; simp
    | succ n ih =>
      by_cases hb : (roundBad L a R μ ε ((roundStep L a R μ ε)^[n] S₀)).Nonempty
      · right
        have hn : n ≤ ((roundStep L a R μ ε)^[n] S₀).card := by
          rcases ih with h | h
          · exact absurd h (Finset.nonempty_iff_ne_empty.mp hb)
          · exact h
        rw [Function.iterate_succ_apply', roundStep_card L a R μ ε _ hb]
        omega
      · left
        have h0 : roundBad L a R μ ε ((roundStep L a R μ ε)^[n] S₀) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hb
        rw [Function.iterate_succ_apply', roundStep_of_empty L a R μ ε _ h0]
        exact h0
  rcases key t with h | h
  · exact h
  · have hle : ((roundStep L a R μ ε)^[t] S₀).card ≤ t := by
      simpa using Finset.card_le_univ ((roundStep L a R μ ε)^[t] S₀)
    have huniv : (roundStep L a R μ ε)^[t] S₀ = Finset.univ :=
      Finset.eq_univ_of_card _ (by simp; omega)
    show roundBad L a R μ ε ((roundStep L a R μ ε)^[t] S₀) = ∅
    rw [huniv]
    unfold roundBad
    apply Finset.filter_false_of_mem
    intro i _ hi
    exact hi.1 (Finset.mem_univ i)

theorem Law.prob_add_not {m : ℕ} (μ : Law m) (p : Finset (Fin m) → Prop) :
    μ.prob p + μ.prob (fun J => ¬ p J) = 1 := by
  unfold Law.prob
  rw [← Finset.sum_add_distrib, ← μ.sum_one]
  apply Finset.sum_congr rfl
  intro J _
  by_cases h : p J <;> simp [h]

/-- The true row survives into the output lists. -/
theorem anchor_mem_outLists (P : RowProblem m t) (A : Fin t → IVec m) (hA : IsRealization P A)
    (R : ℝ) (μ : Law m) (ε : ℝ) (S₀ : Finset (Fin t)) (C : Fin t → Finset (IVec m)) (i : Fin t)
    (hi : i ∉ round L A R μ ε S₀) (hC : A i ∈ C i) :
    A i ∈ outLists L P A R μ ε (round L A R μ ε S₀) C i := by
  unfold outLists
  rw [Finset.mem_filter]
  refine ⟨hC, fun j _ => hA.2.1 i j, ?_⟩
  have hempty := round_bad_empty L A R μ ε S₀
  have hnb : i ∉ roundBad L A R μ ε (round L A R μ ε S₀) := by rw [hempty]; simp
  unfold roundBad at hnb
  rw [Finset.mem_filter] at hnb
  have hle : ¬ ε < μ.prob fun J => ¬ Cheap L R (WS A (round L A R μ ε S₀) ⊓ E J) (A i) := by
    intro h; exact hnb ⟨Finset.mem_univ i, hi, h⟩
  have h1 := Law.prob_add_not μ (fun J => Cheap L R (WS A (round L A R μ ε S₀) ⊓ E J) (A i))
  push_neg at hle
  linarith

end LocalCount.Level
