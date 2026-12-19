import LocalCount.L4.Retain
import LocalCount.L4.OneLevelHyp

/-!
# The stage state and one level step (plan §§1–2, §4)

A state is a family `F` of realizations that agree on the anchor set `S` (with public array `v`),
together with current lists `C`.  A level step applies the one-level inequality (as a hypothesis)
once, then restricts the family by `retain_step`, paying `t log 2` for the choice of the new anchor
set and `|S' \ S| B` for the new anchor values, each lying in a frozen list of log size at most `B`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

/-- The rate parameter `a = log (e m / (k u))`. -/
def aOf (m k u : ℕ) : ℝ := Real.log (Real.exp 1 * m / ((k : ℝ) * u))

/-- `R = 2 a²`. -/
def Rof (m k u : ℕ) : ℝ := 2 * aOf m k u ^ 2

/-- `ε = a⁻⁶`. -/
def Eof (m k u : ℕ) : ℝ := aOf m k u ^ (-(6 : ℝ))

/-- `c = ⌊e^{a/2}⌋`. -/
def cOf (m k u : ℕ) : ℕ := ⌊Real.exp (aOf m k u / 2)⌋₊

/-- A stage state. -/
structure St (m t : ℕ) where
  F : Finset (Fin t → IVec m)
  S : Finset (Fin t)
  v : Fin t → IVec m
  C : Fin t → Finset (IVec m)

/-- The invariant of a stage state. -/
structure St.Inv (P : RowProblem m t) (s : St m t) : Prop where
  ne : s.F.Nonempty
  real : ∀ A ∈ s.F, IsRealization P A
  agree : ∀ A ∈ s.F, ∀ j ∈ s.S, A j = s.v j
  sub : ∀ i, i ∉ s.S → s.C i ⊆ K P s.v s.S i
  mem : ∀ A ∈ s.F, ∀ i, i ∉ s.S → A i ∈ s.C i

lemma subset_roundStep (L : LatticeFacts) (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ)
    (S : Finset (Fin t)) : S ⊆ roundStep L a R μ ε S := by
  unfold roundStep
  split_ifs with h
  · exact Finset.subset_insert _ _
  · exact subset_rfl

lemma subset_round (L : LatticeFacts) (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ)
    (S₀ : Finset (Fin t)) : S₀ ⊆ round L a R μ ε S₀ := by
  unfold Level.round
  have key : ∀ n : ℕ, S₀ ⊆ (roundStep L a R μ ε)^[n] S₀ := by
    intro n
    induction n with
    | zero => exact subset_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_roundStep L a R μ ε _)
  exact key t

lemma WS_congr {a a' : Fin t → IVec m} {S : Finset (Fin t)} (h : ∀ j ∈ S, a j = a' j) :
    WS a S = WS a' S := by
  unfold WS
  apply iInf_congr
  intro j
  apply iInf_congr
  intro hj
  rw [h j hj]

lemma outLists_congr (L : LatticeFacts) (P : RowProblem m t) {a a' : Fin t → IVec m}
    (R : ℝ) (μ : Law m) (ε : ℝ) {S' : Finset (Fin t)} (C : Fin t → Finset (IVec m))
    (h : ∀ j ∈ S', a j = a' j) :
    outLists L P a R μ ε S' C = outLists L P a' R μ ε S' C := by
  funext i
  ext x
  simp only [outLists, Finset.mem_filter, WS_congr h]
  refine and_congr Iff.rfl ?_
  refine and_congr ?_ Iff.rfl
  exact forall₂_congr (fun j hj => by rw [h j hj])

/-- The one-level inequality, restated with named parameters. -/
lemma one_level_inst (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂)
    (P : RowProblem m t) (k : ℕ) (hk : 1 ≤ k) (hu : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u)
    (ha : a₀ ≤ aOf m k P.u) (S : Finset (Fin t)) (aS : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P aS S i) :
    ∃ μ : Law m, ∀ A : Fin t → IVec m, IsRealization P A → (∀ j ∈ S, A j = aS j) →
      ((round L A (Rof m k P.u) μ (Eof m k P.u) S \ S).card : ℝ) ≤
          C₂ * m * aOf m k P.u ^ (-(4 : ℝ)) / Real.log m ∧
      (∀ i, i ∉ round L A (Rof m k P.u) μ (Eof m k P.u) S → A i ∈ C i →
        A i ∈ outLists L P A (Rof m k P.u) μ (Eof m k P.u)
          (round L A (Rof m k P.u) μ (Eof m k P.u) S) C i) ∧
      Hk P (round L A (Rof m k P.u) μ (Eof m k P.u) S)
          (outLists L P A (Rof m k P.u) μ (Eof m k P.u)
            (round L A (Rof m k P.u) μ (Eof m k P.u) S) C) k ≤
        (1 + C₂ * aOf m k P.u ^ (-(1 : ℝ) / 3)) * Hk P S C (k * cOf m k P.u) +
          C₂ * aOf m k P.u ^ (-(1 : ℝ) / 3) := by
  obtain ⟨μ, _, hall⟩ := hOL m t P k hk hu ha S aS C hC
  exact ⟨μ, fun A hA hag => hall A hA hag⟩

/-- One level, applied to a stage state, with the restriction of the family. -/
lemma level_step (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂)
    (P : RowProblem m t) (k : ℕ) (hk : 1 ≤ k) (hu : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u)
    (ha : a₀ ≤ aOf m k P.u) (s : St m t) (hs : s.Inv P)
    (S0 : Finset (Fin t)) (hS0 : S0 ⊆ s.S) (Cf : Fin t → Finset (IVec m)) (B : ℝ) (hB0 : 0 ≤ B)
    (hfro : ∀ A ∈ s.F, ∀ j, j ∉ S0 → A j ∈ Cf j)
    (hBf : ∀ j, j ∉ S0 → logc (Cf j) ≤ B) :
    ∃ s' : St m t, s'.Inv P ∧ s'.F ⊆ s.F ∧ s.S ⊆ s'.S ∧
      logc s.F ≤ logc s'.F + t * Real.log 2 + ((s'.S \ s.S).card : ℝ) * B ∧
      ((s'.S \ s.S).card : ℝ) ≤ C₂ * m * aOf m k P.u ^ (-(4 : ℝ)) / Real.log m ∧
      Hk P s'.S s'.C k ≤
        (1 + C₂ * aOf m k P.u ^ (-(1 : ℝ) / 3)) * Hk P s.S s.C (k * cOf m k P.u) +
          C₂ * aOf m k P.u ^ (-(1 : ℝ) / 3) := by
  obtain ⟨μ, hμ⟩ := one_level_inst L hOL P k hk hu ha s.S s.v s.C hs.sub
  have hCf : ∀ A ∈ s.F, ∀ j ∈ round L A (Rof m k P.u) μ (Eof m k P.u) s.S \ s.S,
      A j ∈ Cf j ∧ logc (Cf j) ≤ B := by
    intro A hA j hj
    have hjS : j ∉ s.S := (Finset.mem_sdiff.mp hj).2
    have hj0 : j ∉ S0 := fun h => hjS (hS0 h)
    exact ⟨hfro A hA j hj0, hBf j hj0⟩
  obtain ⟨F', S', hF'F, hF'ne, hφ, hagree, hlog⟩ :=
    retain_step s.F hs.ne s.S (fun A => round L A (Rof m k P.u) μ (Eof m k P.u) s.S) Cf B hB0 hCf
  obtain ⟨A0, hA0⟩ := hF'ne
  have hφ0 : round L A0 (Rof m k P.u) μ (Eof m k P.u) s.S = S' := hφ A0 hA0
  have hsub : s.S ⊆ S' := by
    rw [← hφ0]
    exact subset_round L A0 _ μ _ s.S
  have hone := hμ A0 (hs.real A0 (hF'F hA0)) (hs.agree A0 (hF'F hA0))
  rw [hφ0] at hone
  obtain ⟨hcard, _, hH⟩ := hone
  have hagS : ∀ A ∈ F', ∀ j ∈ S', A j = A0 j := by
    intro A hA j hj
    by_cases hjS : j ∈ s.S
    · rw [hs.agree A (hF'F hA) j hjS, hs.agree A0 (hF'F hA0) j hjS]
    · exact hagree A hA A0 hA0 j (Finset.mem_sdiff.mpr ⟨hj, hjS⟩)
  refine ⟨⟨F', S', A0, outLists L P A0 (Rof m k P.u) μ (Eof m k P.u) S' s.C⟩, ?_, hF'F,
    hsub, hlog, hcard, hH⟩
  refine ⟨⟨A0, hA0⟩, fun A hA => hs.real A (hF'F hA), ?_, ?_, ?_⟩
  · intro A hA j hj
    exact hagS A hA j hj
  · intro i hi x hx
    have hiS : i ∉ s.S := fun h => hi (hsub h)
    change x ∈ outLists L P A0 (Rof m k P.u) μ (Eof m k P.u) S' s.C i at hx
    simp only [outLists, Finset.mem_filter] at hx
    obtain ⟨hxC, hxeq, _⟩ := hx
    have hxK := hs.sub i hiS hxC
    simp only [K, Finset.mem_filter] at hxK
    change x ∈ K P A0 S' i
    simp only [K, Finset.mem_filter]
    exact ⟨hxK.1, hxK.2.1, hxeq⟩
  · intro A hA i hi
    have hiS : i ∉ s.S := fun h => hi (hsub h)
    have hAone := hμ A (hs.real A (hF'F hA)) (hs.agree A (hF'F hA))
    have hφA : round L A (Rof m k P.u) μ (Eof m k P.u) s.S = S' := hφ A hA
    rw [hφA] at hAone
    obtain ⟨_, hmem, _⟩ := hAone
    have h1 := hmem i hi (hs.mem A (hF'F hA) i hiS)
    have hcongr : outLists L P A (Rof m k P.u) μ (Eof m k P.u) S' s.C =
        outLists L P A0 (Rof m k P.u) μ (Eof m k P.u) S' s.C :=
      outLists_congr L P _ μ _ s.C (fun j hj => hagS A hA j hj)
    rw [hcongr] at h1
    exact h1

end LocalCount.L4
