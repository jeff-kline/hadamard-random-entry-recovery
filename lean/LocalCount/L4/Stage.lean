import LocalCount.L4.Chain

/-!
# Accounting over a sequence of stages, the initial state, and the closing bound
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

/-- Sequential accounting: run `N` stages, each paying `c n` plus its anchors at the previous rate. -/
lemma run_stages (P : RowProblem m t) (ρ α c : ℕ → ℝ) (N : ℕ)
    (hρ : ∀ n, 0 ≤ ρ n)
    (hstage : ∀ n < N, ∀ σ : St m t, σ.Inv P →
      (∀ i, i ∉ σ.S → logc (σ.C i) ≤ P.u * ρ n) →
      ∃ σ' : St m t, σ'.Inv P ∧ σ'.F ⊆ σ.F ∧
        logc σ.F ≤ logc σ'.F + c n + α n * (P.u * ρ n) ∧
        ∀ i, i ∉ σ'.S → logc (σ'.C i) ≤ P.u * ρ (n + 1))
    (σ0 : St m t) (h0 : σ0.Inv P) (hρ0 : ∀ i, i ∉ σ0.S → logc (σ0.C i) ≤ P.u * ρ 0) :
    ∃ σN : St m t, σN.Inv P ∧ σN.F ⊆ σ0.F ∧
      logc σ0.F ≤ logc σN.F + ∑ n ∈ range N, (c n + α n * (P.u * ρ n)) ∧
      ∀ i, i ∉ σN.S → logc (σN.C i) ≤ P.u * ρ N := by
  have key : ∀ n ≤ N, ∃ σn : St m t, σn.Inv P ∧ σn.F ⊆ σ0.F ∧
      logc σ0.F ≤ logc σn.F + ∑ j ∈ range n, (c j + α j * (P.u * ρ j)) ∧
      ∀ i, i ∉ σn.S → logc (σn.C i) ≤ P.u * ρ n := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨σ0, h0, subset_rfl, by simp, hρ0⟩
    | succ n ih =>
      intro hn
      obtain ⟨σn, hσn, hF, hlog, hrate⟩ := ih (by omega)
      obtain ⟨σ', hσ', hF', hlog', hrate'⟩ := hstage n (by omega) σn hσn hrate
      refine ⟨σ', hσ', hF'.trans hF, ?_, hrate'⟩
      rw [Finset.sum_range_succ]
      linarith
  exact key N le_rfl

/-- A state with all unanchored lists of log size at most `B` has a family of log size at most `t B`. -/
lemma logc_F_le (P : RowProblem m t) (σ : St m t) (hσ : σ.Inv P) (B : ℝ)
    (hB : ∀ i, i ∉ σ.S → logc (σ.C i) ≤ B) (hB0 : 0 ≤ B) :
    logc σ.F ≤ t * B := by
  let g : (Fin t → IVec m) → (Fin t → IVec m) := fun A j => if j ∈ σ.S then 0 else A j
  have hsub : σ.F.image g ⊆ Fintype.piFinset (fun j => if j ∈ σ.S then ({0} : Finset (IVec m)) else σ.C j) := by
    intro Y hY
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hY
    rw [Fintype.mem_piFinset]
    intro j
    by_cases hj : j ∈ σ.S
    · show (if j ∈ σ.S then (0 : IVec m) else A j) ∈
        (if j ∈ σ.S then ({0} : Finset (IVec m)) else σ.C j)
      rw [if_pos hj, if_pos hj]
      exact Finset.mem_singleton_self _
    · show (if j ∈ σ.S then (0 : IVec m) else A j) ∈
        (if j ∈ σ.S then ({0} : Finset (IVec m)) else σ.C j)
      rw [if_neg hj, if_neg hj]
      exact hσ.mem A hA j hj
  have hinj : Set.InjOn g (σ.F : Set (Fin t → IVec m)) := by
    intro A hA A' hA' e
    funext j
    by_cases hj : j ∈ σ.S
    · rw [hσ.agree A hA j hj, hσ.agree A' hA' j hj]
    · have := congrFun e j
      simpa [g, hj] using this
  set Pr : ℝ := ∏ j, (if j ∈ σ.S then (1 : ℝ) else ((σ.C j).card : ℝ)) with hPr
  have hpos : 0 < Pr := by
    apply Finset.prod_pos
    intro j _
    by_cases hj : j ∈ σ.S
    · rw [if_pos hj]; exact one_pos
    · rw [if_neg hj]
      obtain ⟨A0, hA0⟩ := hσ.ne
      have : (σ.C j).Nonempty := ⟨A0 j, hσ.mem A0 hA0 j hj⟩
      exact_mod_cast Finset.card_pos.mpr this
  have hcard : (σ.F.card : ℝ) ≤ Pr := by
    have h1 : σ.F.card = (σ.F.image g).card := (Finset.card_image_of_injOn hinj).symm
    have h2 : (σ.F.image g).card ≤
        (Fintype.piFinset (fun j => if j ∈ σ.S then ({0} : Finset (IVec m)) else σ.C j)).card :=
      Finset.card_le_card hsub
    rw [Fintype.card_piFinset] at h2
    have h3 : (σ.F.card : ℝ) ≤ ((∏ j, (if j ∈ σ.S then ({0} : Finset (IVec m)) else σ.C j).card : ℕ) : ℝ) := by
      rw [h1]; exact_mod_cast h2
    rw [Nat.cast_prod] at h3
    refine le_trans h3 (le_of_eq ?_)
    rw [hPr]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ σ.S
    · simp [hj]
    · simp [hj]
  have hlogP : Real.log Pr ≤ t * B := by
    rw [hPr, Real.log_prod]
    · have : ∀ j ∈ (Finset.univ : Finset (Fin t)),
          Real.log (if j ∈ σ.S then (1 : ℝ) else ((σ.C j).card : ℝ)) ≤ B := by
        intro j _
        by_cases hj : j ∈ σ.S
        · rw [if_pos hj]; simpa using hB0
        · rw [if_neg hj]
          obtain ⟨A0, hA0⟩ := hσ.ne
          have hne : (σ.C j).Nonempty := ⟨A0 j, hσ.mem A0 hA0 j hj⟩
          have := hB j hj
          rwa [logc_of_nonempty hne] at this
      refine le_trans (Finset.sum_le_sum this) (le_of_eq ?_)
      simp
    · intro j _
      by_cases hj : j ∈ σ.S
      · rw [if_pos hj]; exact one_ne_zero
      · rw [if_neg hj]
        obtain ⟨A0, hA0⟩ := hσ.ne
        have : (σ.C j).Nonempty := ⟨A0 j, hσ.mem A0 hA0 j hj⟩
        exact_mod_cast (Finset.card_pos.mpr this).ne'
  have hle : (σ.F.card : ℝ) ≤ Real.exp (t * B) := by
    calc (σ.F.card : ℝ) ≤ Pr := hcard
      _ = Real.exp (Real.log Pr) := (Real.exp_log hpos).symm
      _ ≤ Real.exp (t * B) := Real.exp_le_exp.mpr hlogP
  have h1' : (1 : ℝ) ≤ Real.exp (t * B) :=
    Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hB0)
  have := logc_le_of_card_le hle h1'
  rwa [Real.log_exp] at this

/-- The initial state: the full family, no anchors, the full lists `𝒦_i(∅)`. -/
def initState (P : RowProblem m t) (F : Finset (Fin t → IVec m)) (A0 : Fin t → IVec m) :
    St m t := ⟨F, ∅, A0, fun i => K P A0 ∅ i⟩

lemma initState_inv (P : RowProblem m t) (F : Finset (Fin t → IVec m)) (hF : F.Nonempty)
    (hreal : ∀ A ∈ F, IsRealization P A) (A0 : Fin t → IVec m) :
    (initState P F A0).Inv P := by
  refine ⟨hF, hreal, ?_, ?_, ?_⟩
  · intro A _ j hj
    exact absurd hj (by simp [initState])
  · intro i _ x hx
    exact hx
  · intro A hA i _
    have hr := hreal A hA
    simp only [initState, K, Finset.mem_filter]
    refine ⟨?_, hr.2.2 i, fun j hj => absurd hj (by simp [initState])⟩
    unfold signVecs
    rw [Fintype.mem_piFinset]
    intro k
    have := hr.1 i k
    simpa using this

/-- Initial rate: each full list has log size at most `u log(3em/u)`. -/
lemma initState_rate (P : RowProblem m t) (F : Finset (Fin t → IVec m)) (A0 : Fin t → IVec m)
    (hum : P.u ≤ m) (i : Fin t) (hi : i ∉ (initState P F A0).S) :
    logc ((initState P F A0).C i) ≤ P.u * Real.log (3 * Real.exp 1 * m / (P.u : ℝ)) := by
  have h1 := logc_list_le P (initState P F A0).S (initState P F A0).v (initState P F A0).C
    (fun i _ => subset_rfl) hi
  have h2 := Hk_le_l1 P (initState P F A0).S (initState P F A0).C 1 le_rfl (by simpa using hum)
  have hu : (0 : ℝ) ≤ P.u := Nat.cast_nonneg _
  have h3 := mul_le_mul_of_nonneg_left h2 hu
  simp only [Nat.cast_one, one_mul] at h3
  linarith

end LocalCount.L4
