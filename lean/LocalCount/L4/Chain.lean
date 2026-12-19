import LocalCount.L4.SchedSeq
import LocalCount.L4.DenseL1

/-!
# The reverse-order level recursion (plan §4)

Starting from a stage state `σ` with lists `σ.C`, the levels `i = s-1, …, 0` are run in this order.
After `n` levels the state is `σ'`, and
`1 + H_{k_{s-n}}(σ') ≤ ∏_{j<n}(1 + x_{s-1-j}) · (1 + H_{k_s}(σ))`
with `x_i = C₂ a_i^{-1/3}`, the family has shrunk by at most `n t log 2 + (new anchors) B` in log size,
and the new anchors number at most `∑_{j<n} C₂ m a_{s-1-j}^{-4} / log m`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma final_scalar {H H0 X P : ℝ} (hH0 : 0 ≤ H0) (hX0 : 0 ≤ X) (hX : X ≤ 1 / 2)
    (hP : P ≤ 1 + 2 * X) (hP0 : 0 ≤ P) (h : 1 + H ≤ P * (1 + H0)) : H ≤ 2 * H0 + 2 * X := by
  have h1 : P * (1 + H0) ≤ (1 + 2 * X) * (1 + H0) := mul_le_mul_of_nonneg_right hP (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hX) hH0]

lemma Hk_nonneg (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m))
    (k : ℕ) : 0 ≤ Hk P S C k := by
  unfold Hk
  apply div_nonneg
  · apply Real.log_nonneg
    exact Nat.one_le_cast.mpr (Finset.card_pos.mpr (card_Ysums_pos P S C k))
  · positivity

lemma chain_levels (L : LatticeFacts) {a₀ C₂ : ℝ} (hOL : OLBody L a₀ C₂) (hC2 : 0 ≤ C₂)
    (P : RowProblem m t) (hu : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u)
    {T : ℝ} (hT : a₀ ≤ T) (hT4 : 4 ≤ T) (s : ℕ)
    (hsT : ∀ i < s, T ≤ aOf m (kseq m P.u i) P.u)
    (hk1 : ∀ i < s, 1 ≤ kseq m P.u i)
    (σ : St m t) (hσ : σ.Inv P) (S0 : Finset (Fin t)) (hS0 : S0 ⊆ σ.S)
    (Cf : Fin t → Finset (IVec m)) (B : ℝ) (hB0 : 0 ≤ B)
    (hfro : ∀ A ∈ σ.F, ∀ j, j ∉ S0 → A j ∈ Cf j)
    (hBf : ∀ j, j ∉ S0 → logc (Cf j) ≤ B) :
    ∀ n ≤ s, ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧ σ.S ⊆ σ'.S ∧
      logc σ.F ≤ logc σ'.F + n * (t * Real.log 2) + ((σ'.S \ σ.S).card : ℝ) * B ∧
      ((σ'.S \ σ.S).card : ℝ) ≤
        ∑ j ∈ range n, C₂ * m * aOf m (kseq m P.u (s - 1 - j)) P.u ^ (-(4 : ℝ)) / Real.log m ∧
      1 + Hk P σ'.S σ'.C (kseq m P.u (s - n)) ≤
        (∏ j ∈ range n, (1 + C₂ * aOf m (kseq m P.u (s - 1 - j)) P.u ^ (-(1 : ℝ) / 3))) *
          (1 + Hk P σ.S σ.C (kseq m P.u s)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨σ, hσ, subset_rfl, subset_rfl, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp
  | succ n ih =>
    intro hn
    obtain ⟨σ', hσ', hF', hS', hlog', hcard', hH'⟩ := ih (by omega)
    set i : ℕ := s - 1 - n with hi
    have his : i < s := by omega
    have hTi := hsT i his
    have hsucc : s - n = i + 1 := by omega
    have hcsub : S0 ⊆ σ'.S := hS0.trans hS'
    obtain ⟨σ'', hσ'', hF'', hS'', hlog'', hcard'', hH''⟩ :=
      level_step L hOL P (kseq m P.u i) (hk1 i his) hu (le_trans hT hTi) σ' hσ' S0 hcsub Cf B hB0
        (fun A hA j hj => hfro A (hF' hA) j hj) hBf
    refine ⟨σ'', hσ'', hF''.trans hF', hS'.trans hS'', ?_, ?_, ?_⟩
    · have hsub : σ''.S \ σ.S = (σ'.S \ σ.S) ∪ (σ''.S \ σ'.S) := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases h : x ∈ σ'.S
          · left; exact ⟨h, h2⟩
          · right; exact ⟨h1, h⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨hS'' h1, h2⟩
          · exact ⟨h1, fun h => h2 (hS' h)⟩
      have hdisj : Disjoint (σ'.S \ σ.S) (σ''.S \ σ'.S) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
      have hc : ((σ''.S \ σ.S).card : ℝ) = (σ'.S \ σ.S).card + (σ''.S \ σ'.S).card := by
        rw [hsub, Finset.card_union_of_disjoint hdisj]
        push_cast
        ring
      have hmul : ((σ''.S \ σ.S).card : ℝ) * B =
          ((σ'.S \ σ.S).card : ℝ) * B + ((σ''.S \ σ'.S).card : ℝ) * B := by
        rw [hc]; ring
      push_cast
      linarith
    · rw [Finset.sum_range_succ]
      have hc : ((σ''.S \ σ.S).card : ℝ) ≤ (σ'.S \ σ.S).card + (σ''.S \ σ'.S).card := by
        have hsub : σ''.S \ σ.S ⊆ (σ'.S \ σ.S) ∪ (σ''.S \ σ'.S) := by
          intro x hx
          rw [Finset.mem_sdiff] at hx
          rw [Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
          by_cases h : x ∈ σ'.S
          · left; exact ⟨h, hx.2⟩
          · right; exact ⟨hx.1, h⟩
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        exact_mod_cast this
      have hi' : s - 1 - n = i := rfl
      rw [hi']
      linarith
    · have hsucc' : s - (n + 1) = i := by omega
      rw [hsucc] at hH'
      rw [hsucc']
      rw [Finset.prod_range_succ]
      have hi' : s - 1 - n = i := rfl
      rw [hi']
      have hk' : kseq m P.u i * cOf m (kseq m P.u i) P.u = kseq m P.u (i + 1) := rfl
      rw [hk'] at hH''
      set x : ℝ := C₂ * aOf m (kseq m P.u i) P.u ^ (-(1 : ℝ) / 3) with hx
      have hx0 : 0 ≤ x := by
        have ha : 0 < aOf m (kseq m P.u i) P.u := by linarith
        exact mul_nonneg hC2 (Real.rpow_nonneg ha.le _)
      have h1 : 1 + Hk P σ''.S σ''.C (kseq m P.u i) ≤
          (1 + x) * (1 + Hk P σ'.S σ'.C (kseq m P.u (i + 1))) := by nlinarith
      calc 1 + Hk P σ''.S σ''.C (kseq m P.u i)
          ≤ (1 + x) * (1 + Hk P σ'.S σ'.C (kseq m P.u (i + 1))) := h1
        _ ≤ (1 + x) * ((∏ j ∈ range n, (1 + C₂ * aOf m (kseq m P.u (s - 1 - j)) P.u ^
              (-(1 : ℝ) / 3))) * (1 + Hk P σ.S σ.C (kseq m P.u s))) :=
            mul_le_mul_of_nonneg_left hH' (by linarith)
        _ = _ := by ring

end LocalCount.L4
