import LocalCount.Defs
import LocalCount.Adaptive.Potential

/-!
# Lemma 7.2(ii): the loop with triggers, and the size bound from a witness walk (M3b, stage 1b)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Step (b): the loop, with the set `Y` of triggering words. -/
lemma loop_exists' (Aj : Finset ι) (V : Finset (ι → Bool)) (x : ι → Bool) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ n : ℕ, ∀ A0 : Finset ι, A0 ⊆ Aj → (Aj \ A0).card ≤ n →
      ∃ (A' : Finset ι) (Y : Finset (ι → Bool)), A0 ⊆ A' ∧ A' ⊆ Aj ∧ Y ⊆ V ∧
        (∀ y ∈ V, ((Dset x y ∩ (Aj \ A')).card : ℝ) ≤ θ) ∧
        (∀ y ∈ Y, θ < ((Dset x y ∩ (Aj \ A0)).card : ℝ)) ∧
        θ * (Y.card : ℝ) ≤ (A'.card : ℝ) - (A0.card : ℝ) ∧ Y.card + A0.card ≤ A'.card ∧
        A' \ A0 ⊆ Y.biUnion (fun y => Dset x y) := by
  intro n
  induction n with
  | zero =>
    intro A0 h0 hc
    refine ⟨A0, ∅, subset_rfl, h0, Finset.empty_subset _, fun y _ => ?_, by simp, by simp,
      by simp, by simp⟩
    have h1 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Dset x y) (s₂ := Aj \ A0))
    have : (Dset x y ∩ (Aj \ A0)).card = 0 := by omega
    rw [this]
    simpa using hθ
  | succ n ih =>
    intro A0 h0 hc
    by_cases hall : ∀ y ∈ V, ((Dset x y ∩ (Aj \ A0)).card : ℝ) ≤ θ
    · exact ⟨A0, ∅, subset_rfl, h0, Finset.empty_subset _, hall, by simp, by simp, by simp,
        by simp⟩
    · push_neg at hall
      obtain ⟨y, hy, hlt⟩ := hall
      have hFpos : 0 < (Dset x y ∩ (Aj \ A0)).card := by
        have : (0 : ℝ) < ((Dset x y ∩ (Aj \ A0)).card : ℝ) := lt_of_le_of_lt hθ hlt
        exact_mod_cast this
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hFpos
      have hFsub : Dset x y ∩ (Aj \ A0) ⊆ Aj \ A0 := Finset.inter_subset_right
      have hsub1 : A0 ∪ (Dset x y ∩ (Aj \ A0)) ⊆ Aj := by
        intro c hc'
        rcases Finset.mem_union.mp hc' with h | h
        · exact h0 h
        · exact (Finset.mem_sdiff.mp (hFsub h)).1
      have hdisj : Disjoint A0 (Dset x y ∩ (Aj \ A0)) :=
        Finset.disjoint_left.mpr
          (fun c hc1 hc2 => (Finset.mem_sdiff.mp (hFsub hc2)).2 hc1)
      have hcard1 : (A0 ∪ (Dset x y ∩ (Aj \ A0))).card
          = A0.card + (Dset x y ∩ (Aj \ A0)).card := Finset.card_union_of_disjoint hdisj
      have hlt2 : (Aj \ (A0 ∪ (Dset x y ∩ (Aj \ A0)))).card < (Aj \ A0).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left)]
        exact ⟨z, (Finset.mem_inter.mp hz).2,
          fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hz)⟩
      obtain ⟨A', Y1, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        ih (A0 ∪ (Dset x y ∩ (Aj \ A0))) hsub1 (by omega)
      have hyY1 : y ∉ Y1 := by
        intro hyY
        have := h5 y hyY
        have hz0 : Dset x y ∩ (Aj \ (A0 ∪ (Dset x y ∩ (Aj \ A0)))) = ∅ := by
          ext c
          simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union,
            Finset.notMem_empty, iff_false]
          rintro ⟨hcD, hcAj, hcn⟩
          exact hcn (Or.inr (Finset.mem_inter.mpr ⟨hcD, Finset.mem_sdiff.mpr
            ⟨hcAj, fun h => hcn (Or.inl h)⟩⟩))
        rw [hz0] at this
        simp at this
        linarith
      have hcardF : (A0.card : ℝ) + ((Dset x y ∩ (Aj \ A0)).card : ℝ)
          = ((A0 ∪ (Dset x y ∩ (Aj \ A0))).card : ℝ) := by
        rw [hcard1]; push_cast; ring
      refine ⟨A', insert y Y1, Finset.subset_union_left.trans h1, h2,
        Finset.insert_subset hy h3, h4, ?_, ?_, ?_, ?_⟩
      · intro y' hy'
        rcases Finset.mem_insert.mp hy' with h | h
        · rw [h]; exact hlt
        · have := h5 y' h
          refine lt_of_lt_of_le this ?_
          exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter subset_rfl
            (Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left))
      · rw [Finset.card_insert_of_notMem hyY1]
        push_cast
        nlinarith
      · rw [Finset.card_insert_of_notMem hyY1]
        omega
      · intro c hc'
        have hcA' := (Finset.mem_sdiff.mp hc').1
        have hcA0 := (Finset.mem_sdiff.mp hc').2
        by_cases hcm : c ∈ A0 ∪ (Dset x y ∩ (Aj \ A0))
        · rcases Finset.mem_union.mp hcm with h | h
          · exact absurd h hcA0
          · exact Finset.mem_biUnion.mpr ⟨y, Finset.mem_insert_self _ _,
              (Finset.mem_inter.mp h).1⟩
        · obtain ⟨y', hy'Y, hcy'⟩ :=
            Finset.mem_biUnion.mp (h8 (Finset.mem_sdiff.mpr ⟨hcA', hcm⟩))
          exact Finset.mem_biUnion.mpr ⟨y', Finset.mem_insert_of_mem hy'Y, hcy'⟩

/-- Lemma 7.2(ii), algebra: a witness walk bounds `|A_{j+1}|`. -/
lemma bound_W (S : Setting ι) {q rho eps : ℝ} {R : Finset (CW S)} {Pk Bk : ℕ → Finset ι}
    {n T L s : ℕ} {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} {A1 : Finset ι}
    (hlam : 0 < S.lam) (heps : 0 < eps) (hrho : 0 ≤ rho) (hq : q = 16 * S.lam / eps)
    (hRne : R.Nonempty) (hC : Core S R Pk n x τ) (hsL : s ≤ L)
    (hcov : A1 ⊆ Cov S Bk x τ)
    (hsum : ∑ ω ∈ valid S R T L, wgt S q R T Pk Bk n ω ≤ 1 / 2)
    (hstep : stepSum (aS S) x ≤ 2 * rho + 2 * (A1.card : ℝ) / eps)
    (hTl : (T : ℝ) * Real.log 2 ≤ S.lam * rho)
    (hRc : (R.card : ℝ) ≤ Real.exp (S.lam * rho)) :
    (A1.card : ℝ) ≤ eps * rho / 2 := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    have : A1 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      have := hcov hc
      simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨e, _⟩ := this
      exact e.elim0
    rw [this]
    simp
    positivity
  · have hr : 0 < (R.card : ℝ) := by exact_mod_cast hRne.card_pos
    have hω : (⟨s, x, τ⟩ : LW S T) ∈ valid S R T L := by
      unfold valid
      rw [Finset.mem_filter, Finset.mem_sigma]
      exact ⟨⟨Finset.mem_Icc.mpr ⟨hs, hsL⟩, Finset.mem_univ _⟩, hC.1, hC.2.1⟩
    have hle := Finset.single_le_sum (f := wgt S q R T Pk Bk n)
      (fun ω _ => wgt_nonneg S q R T Pk Bk n ω) hω
    have hq0 : 0 < q := by rw [hq]; positivity
    set Usum : ℝ := ∑ t ∈ range n, ((Uset S t (Bk t) (⟨s, x, τ⟩ : LW S T)).card : ℝ) with hUsum
    have hw : wgt S q R T Pk Bk n ⟨s, x, τ⟩
        = w0 S R T ⟨s, x, τ⟩ * Real.exp (q * Usum) := by
      unfold wgt
      congr 1
      rw [hUsum, Finset.mul_sum, Real.exp_sum]
      apply Finset.prod_congr rfl
      intro t _
      rw [if_pos]
      show Disjoint (Pk t) (Bk t ∩ ((univ : Finset (Fin s)).filter
        (fun e => t ≤ (τ e : ℕ))).biUnion (Dw S x))
      apply Finset.disjoint_of_subset_right Finset.inter_subset_right
      rw [Finset.disjoint_biUnion_right]
      intro e he
      exact hC.2.2.2 e t (Finset.mem_filter.mp he).2
    have hWle : (A1.card : ℝ) ≤ Usum := by
      have hsub : A1 ⊆ (range n).biUnion (fun t => Uset S t (Bk t) (⟨s, x, τ⟩ : LW S T)) := by
        intro c hc
        have := hcov hc
        simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at this
        obtain ⟨e, hce, t, ht, hcb⟩ := this
        rw [Finset.mem_biUnion]
        refine ⟨t, Finset.mem_range.mpr (lt_of_le_of_lt ht (hC.2.2.1 e)), ?_⟩
        show c ∈ Bk t ∩ ((univ : Finset (Fin s)).filter
          (fun e => t ≤ (τ e : ℕ))).biUnion (Dw S x)
        exact Finset.mem_inter.mpr ⟨hcb, Finset.mem_biUnion.mpr
          ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, hce⟩⟩
      have h2 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      rw [hUsum]
      exact_mod_cast h2
    have hlog := walk_log_bound (r := (R.card : ℝ)) (q := q) (lam := S.lam)
      (D := stepSum (aS S) x) (T := T) (t0 := 1) hr (fun _ => Usum)
      (fun t => w0 S R T ⟨s, x, τ⟩ * Real.exp (q * Usum * (t : ℝ)))
      (by simp [w0]) (by
        intro t ht
        have : t = 0 := by omega
        subst this
        simp)
      (by
        have h1 : w0 S R T ⟨s, x, τ⟩ * Real.exp (q * Usum * ((1 : ℕ) : ℝ))
            = wgt S q R T Pk Bk n ⟨s, x, τ⟩ := by
          rw [hw]; simp
        rw [h1]
        exact le_trans hle hsum)
    simp only [Finset.sum_range_one] at hlog
    have hlogR : Real.log (R.card : ℝ) ≤ S.lam * rho := by
      have := Real.log_le_log hr hRc
      rwa [Real.log_exp] at this
    have hD : 2 * S.lam * stepSum (aS S) x ≤ 2 * S.lam * (2 * rho + 2 * (A1.card : ℝ) / eps) :=
      mul_le_mul_of_nonneg_left hstep (by positivity)
    have hqW : q * (A1.card : ℝ) ≤ q * Usum := mul_le_mul_of_nonneg_left hWle hq0.le
    have main : q * (A1.card : ℝ)
        ≤ 2 * S.lam * (2 * rho + 2 * (A1.card : ℝ) / eps) + S.lam * rho + S.lam * rho := by
      linarith
    set W : ℝ := (A1.card : ℝ) with hW
    have hu : eps * eps⁻¹ = 1 := mul_inv_cancel₀ heps.ne'
    have hq' : q = 16 * S.lam * eps⁻¹ := by rw [hq, div_eq_mul_inv]
    have hdiv : 2 * W / eps = 2 * (W * eps⁻¹) := by rw [div_eq_mul_inv]; ring
    rw [hq', hdiv] at main
    have h12 : S.lam * (12 * (eps⁻¹ * W)) ≤ S.lam * (6 * rho) := by nlinarith
    have h13 : 12 * (eps⁻¹ * W) ≤ 6 * rho := le_of_mul_le_mul_left h12 hlam
    have : W = eps * (eps⁻¹ * W) := by rw [← mul_assoc, hu, one_mul]
    rw [this]
    nlinarith [heps]

end LocalCount.Adaptive
