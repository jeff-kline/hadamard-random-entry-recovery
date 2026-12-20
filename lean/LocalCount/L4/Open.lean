import LocalCount.L4.State
import LocalCount.Level.Proofs.Anchors

/-!
# The opening round (plan §2, "For an opening")

The `(R, δ_{[m]}, ½)`-round: the law is the point mass on the full coordinate set, `E_{[m]} = ⊤`.
After `t` steps the round is at a fixed point, so every remaining row is `R`-cheap on `W_{S'}`, and
the lists `outLists` keep exactly the cheap members of the current lists.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

/-- The point mass on the full coordinate set. -/
def ptMass (m : ℕ) : Law m where
  w J := if J = Finset.univ then 1 else 0
  nonneg J := by split_ifs <;> norm_num
  sum_one := by simp

lemma ptMass_meanCard : (ptMass m).meanCard = m := by
  unfold Law.meanCard
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m))]
  · simp [ptMass]
  · intro J _ hJ
    simp [ptMass, hJ]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma ptMass_prob (prop : Finset (Fin m) → Prop) :
    (ptMass m).prob prop = if prop Finset.univ then 1 else 0 := by
  unfold Law.prob
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin m))]
  · simp [ptMass]
  · intro J _ hJ
    simp [ptMass, hJ]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma E_univ : E (Finset.univ : Finset (Fin m)) = ⊤ := by
  unfold E
  simp

lemma inf_E_univ (W : Sub m) : W ⊓ E (Finset.univ : Finset (Fin m)) = W := by
  rw [E_univ, inf_top_eq]

section roundfix

variable (L : LatticeFacts) (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ)

lemma roundStep_cases (X : Finset (Fin t)) :
    roundStep L a R μ ε X = X ∨ (roundStep L a R μ ε X).card = X.card + 1 := by
  unfold roundStep
  by_cases hb : (roundBad L a R μ ε X).Nonempty
  · rw [dif_pos hb]
    right
    have hmem := Finset.min'_mem (roundBad L a R μ ε X) hb
    have hnot : (roundBad L a R μ ε X).min' hb ∉ X := by
      unfold roundBad at hmem
      exact (Finset.mem_filter.mp hmem).2.1
    exact Finset.card_insert_of_notMem hnot
  · rw [dif_neg hb]
    left
    rfl

lemma roundStep_fixed_iff (X : Finset (Fin t)) :
    roundStep L a R μ ε X = X ↔ roundBad L a R μ ε X = ∅ := by
  constructor
  · intro h
    by_contra hne
    have hb : (roundBad L a R μ ε X).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
    have hmem := Finset.min'_mem (roundBad L a R μ ε X) hb
    have hnot : (roundBad L a R μ ε X).min' hb ∉ X := by
      unfold roundBad at hmem
      exact (Finset.mem_filter.mp hmem).2.1
    have h2 : roundStep L a R μ ε X = insert ((roundBad L a R μ ε X).min' hb) X := by
      unfold roundStep
      rw [dif_pos hb]
    rw [h2] at h
    have hin : (roundBad L a R μ ε X).min' hb ∈
        insert ((roundBad L a R μ ε X).min' hb) X := Finset.mem_insert_self _ _
    rw [h] at hin
    exact hnot hin
  · intro h
    unfold roundStep
    rw [dif_neg (by rw [h]; exact Finset.not_nonempty_empty)]

lemma round_fixed (S₀ : Finset (Fin t)) :
    roundStep L a R μ ε (round L a R μ ε S₀) = round L a R μ ε S₀ := by
  have key : ∀ n : ℕ, roundStep L a R μ ε ((roundStep L a R μ ε)^[n] S₀) =
      (roundStep L a R μ ε)^[n] S₀ ∨ S₀.card + n ≤ ((roundStep L a R μ ε)^[n] S₀).card := by
    intro n
    induction n with
    | zero => right; simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (roundStep L a R μ ε)^[n] S₀ = X at ih ⊢
      rcases ih with h | h
      · left
        rw [h, h]
      · rcases roundStep_cases L a R μ ε X with h2 | h2
        · left
          rw [h2, h2]
        · right
          rw [h2]
          omega
  unfold Level.round
  rcases key t with h | h
  · exact h
  · rcases roundStep_cases L a R μ ε ((roundStep L a R μ ε)^[t] S₀) with h2 | h2
    · exact h2
    · exfalso
      have h3 := Finset.card_le_univ (roundStep L a R μ ε ((roundStep L a R μ ε)^[t] S₀))
      rw [Fintype.card_fin] at h3
      omega

lemma roundBad_round_empty (S₀ : Finset (Fin t)) :
    roundBad L a R μ ε (round L a R μ ε S₀) = ∅ :=
  (roundStep_fixed_iff L a R μ ε _).mp (round_fixed L a R μ ε S₀)

end roundfix

/-- After the opening round every remaining row is cheap. -/
lemma round_cheap (L : LatticeFacts) (a : Fin t → IVec m) (R : ℝ) (S₀ : Finset (Fin t))
    {i : Fin t} (hi : i ∉ round L a R (ptMass m) (1 / 2) S₀) :
    Cheap L R (WS a (round L a R (ptMass m) (1 / 2) S₀)) (a i) := by
  by_contra hc
  have hemp := roundBad_round_empty L a R (ptMass m) (1 / 2) S₀
  have hmem : i ∈ roundBad L a R (ptMass m) (1 / 2) (round L a R (ptMass m) (1 / 2) S₀) := by
    unfold roundBad
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hi, ?_⟩
    rw [ptMass_prob]
    rw [inf_E_univ]
    rw [if_pos hc]
    norm_num
  rw [hemp] at hmem
  simp at hmem

lemma mem_outLists_ptMass (L : LatticeFacts) (P : RowProblem m t) (a : Fin t → IVec m) (R : ℝ)
    (S' : Finset (Fin t)) (C : Fin t → Finset (IVec m)) (i : Fin t) (x : IVec m) :
    x ∈ outLists L P a R (ptMass m) (1 / 2) S' C i ↔
      x ∈ C i ∧ (∀ j ∈ S', (∑ k, x k * a j k) = P.G i j) ∧ Cheap L R (WS a S') x := by
  simp only [outLists, Finset.mem_filter, ptMass_prob, inf_E_univ]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hc
    rw [if_neg hc] at h3
    norm_num at h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [if_pos h3]
    norm_num

/-- The opening step. -/
lemma open_step (L : LatticeFacts) (P : RowProblem m t) (hm : 2 ≤ m) {R : ℝ} (hR2 : 2 ≤ R)
    (s : St m t) (hs : s.Inv P)
    (S0 : Finset (Fin t)) (hS0 : S0 ⊆ s.S) (Cf : Fin t → Finset (IVec m)) (B : ℝ) (hB0 : 0 ≤ B)
    (hfro : ∀ A ∈ s.F, ∀ j, j ∉ S0 → A j ∈ Cf j)
    (hBf : ∀ j, j ∉ S0 → logc (Cf j) ≤ B) :
    ∃ s' : St m t, s'.Inv P ∧ s'.F ⊆ s.F ∧ s.S ⊆ s'.S ∧
      logc s.F ≤ logc s'.F + t * Real.log 2 + ((s'.S \ s.S).card : ℝ) * B ∧
      ((s'.S \ s.S).card : ℝ) ≤
        2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) ∧
      (∀ i, i ∉ s'.S → ∀ x ∈ s'.C i, Cheap L R (WS s'.v s'.S) x) := by
  have hCf : ∀ A ∈ s.F, ∀ j ∈ round L A R (ptMass m) (1 / 2) s.S \ s.S,
      A j ∈ Cf j ∧ logc (Cf j) ≤ B := by
    intro A hA j hj
    have hjS : j ∉ s.S := (Finset.mem_sdiff.mp hj).2
    have hj0 : j ∉ S0 := fun h => hjS (hS0 h)
    exact ⟨hfro A hA j hj0, hBf j hj0⟩
  obtain ⟨F', S', hF'F, hF'ne, hφ, hagree, hlog⟩ :=
    retain_step s.F hs.ne s.S (fun A => round L A R (ptMass m) (1 / 2) s.S) Cf B hB0 hCf
  obtain ⟨A0, hA0⟩ := hF'ne
  have hφ0 : round L A0 R (ptMass m) (1 / 2) s.S = S' := hφ A0 hA0
  have hsub : s.S ⊆ S' := by
    rw [← hφ0]
    exact subset_round L A0 R _ _ s.S
  have hcard : ((S' \ s.S).card : ℝ) ≤
      2 * m * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) := by
    have h := Proofs.anchors_aux L hm A0 hR2 (ptMass m) (ε := 1 / 2) (by norm_num) s.S
    rw [hφ0, ptMass_meanCard] at h
    have h2 : ((1 : ℝ) / 2)⁻¹ = 2 := by norm_num
    rw [h2] at h
    exact h
  have hagS : ∀ A ∈ F', ∀ j ∈ S', A j = A0 j := by
    intro A hA j hj
    by_cases hjS : j ∈ s.S
    · rw [hs.agree A (hF'F hA) j hjS, hs.agree A0 (hF'F hA0) j hjS]
    · exact hagree A hA A0 hA0 j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
  refine ⟨⟨F', S', A0, outLists L P A0 R (ptMass m) (1 / 2) S' s.C⟩, ?_, hF'F, hsub, hlog,
    hcard, ?_⟩
  · refine ⟨⟨A0, hA0⟩, fun A hA => hs.real A (hF'F hA), ?_, ?_, ?_⟩
    · intro A hA j hj
      exact hagS A hA j hj
    · intro i hi x hx
      have hiS : i ∉ s.S := fun h => hi (hsub h)
      change x ∈ outLists L P A0 R (ptMass m) (1 / 2) S' s.C i at hx
      rw [mem_outLists_ptMass] at hx
      obtain ⟨hxC, hxeq, _⟩ := hx
      have hxK := hs.sub i hiS hxC
      simp only [K, Finset.mem_filter] at hxK
      change x ∈ K P A0 S' i
      simp only [K, Finset.mem_filter]
      exact ⟨hxK.1, hxK.2.1, hxeq⟩
    · intro A hA i hi
      have hiS : i ∉ s.S := fun h => hi (hsub h)
      change A i ∈ outLists L P A0 R (ptMass m) (1 / 2) S' s.C i
      rw [mem_outLists_ptMass]
      have hAr := hs.real A (hF'F hA)
      refine ⟨hs.mem A (hF'F hA) i hiS, fun j hj => ?_, ?_⟩
      · rw [← hagS A hA j hj]
        exact hAr.2.1 i j
      have hφA : round L A R (ptMass m) (1 / 2) s.S = S' := hφ A hA
      have hi' : i ∉ round L A R (ptMass m) (1 / 2) s.S := by rw [hφA]; exact hi
      have hc := round_cheap L A R s.S hi'
      rw [hφA] at hc
      have hW : WS A S' = WS A0 S' := WS_congr (fun j hj => hagS A hA j hj)
      rw [hW] at hc
      exact hc
  · intro i hi x hx
    change x ∈ outLists L P A0 R (ptMass m) (1 / 2) S' s.C i at hx
    rw [mem_outLists_ptMass] at hx
    exact hx.2.2

end LocalCount.L4
