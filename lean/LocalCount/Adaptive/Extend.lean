import LocalCount.Defs
import LocalCount.Adaptive.Potential

/-!
# Extending the witness walk of a layer by one phase (M3b, stage 1c)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma core_congr_Pk {S : Setting ι} {R : Finset (CW S)} {Pk Pk' : ℕ → Finset ι} {n T s : ℕ}
    {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} (h : ∀ t < n, Pk t = Pk' t)
    (hC : Core S R Pk n x τ) : Core S R Pk' n x τ := by
  refine ⟨hC.1, hC.2.1, hC.2.2.1, ?_⟩
  intro e t ht
  rw [← h t (lt_of_le_of_lt ht (hC.2.2.1 e))]
  exact hC.2.2.2 e t ht

lemma cov_congr_Bk {S : Setting ι} {Bk Bk' : ℕ → Finset ι} {n T s : ℕ}
    {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} (hτ : ∀ e, (τ e : ℕ) < n)
    (h : ∀ t < n, Bk t = Bk' t) : Cov S Bk x τ ⊆ Cov S Bk' x τ := by
  intro c hc
  simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
  obtain ⟨e, hce, t, ht, hcb⟩ := hc
  exact ⟨e, hce, t, ht, by rw [← h t (lt_of_le_of_lt ht (hτ e))]; exact hcb⟩

/-- One phase of the witness walk: connecting step to the new pivot, then round trips. -/
lemma extend (S : Setting ι) {R : Finset (CW S)} {Pk Bk : ℕ → Finset ι} {n0 T m : ℕ}
    (hT : n0 + 1 ≤ T) (xn : CW S) (hxnR : xn ∈ R) (Vp : Finset (ι → Bool)) (hxnV : xn.1 ∈ Vp)
    (A0 A' : Finset ι) (ρi eps : ℝ) (heps : 0 < eps) (hρi : ρi = S.rho (m + n0))
    (Y : Finset (ι → Bool)) (hYV : Y ⊆ Vp)
    (hVag : ∀ y ∈ Vp, ∀ t < n0 + 1, ∀ c ∈ Pk t, xn.1 c = y c)
    (hdiam : ∀ y ∈ Vp, (hammingDist xn.1 y : ℝ) ≤ ρi)
    (hold : (n0 = 0 ∧ A0 = ∅) ∨ (1 ≤ n0 ∧ ∃ (s0 : ℕ) (x0 : Fin (s0 + 1) → CW S) (τ0 : Fin s0 → Fin T),
      Core S R Pk n0 x0 τ0 ∧ s0 ≤ 2 * A0.card + (n0 - 1) ∧
      stepSum (aS S) x0 ≤ ∑ u ∈ range (n0 - 1), S.rho (m + u) + 2 * (A0.card : ℝ) / eps ∧
      A0 ⊆ Cov S Bk x0 τ0 ∧
      ∀ y ∈ Vp, (∀ t < n0, ∀ c ∈ Pk t, (x0 (Fin.last s0)).1 c = y c) ∧
        (hammingDist (x0 (Fin.last s0)).1 y : ℝ) ≤ S.rho (m + n0 - 1)))
    (hYne : ∀ y ∈ Y, y ≠ xn.1) (hYX : ∀ y ∈ Y, y ∈ S.X)
    (hθ : eps * ρi * (Y.card : ℝ) ≤ (A'.card : ℝ) - (A0.card : ℝ))
    (hYc : Y.card + A0.card ≤ A'.card) (hA0 : A0 ⊆ A')
    (hcover : A' \ A0 ⊆ Y.biUnion (fun y => Dset xn.1 y))
    (hAB : A' ⊆ (range (n0 + 1)).biUnion Bk) :
    ∃ (s : ℕ) (x : Fin (s + 1) → CW S) (τ : Fin s → Fin T),
      Core S R Pk (n0 + 1) x τ ∧ s ≤ 2 * A'.card + n0 ∧
      stepSum (aS S) x ≤ ∑ u ∈ range n0, S.rho (m + u) + 2 * (A'.card : ℝ) / eps ∧
      A' ⊆ Cov S Bk x τ ∧ x (Fin.last s) = xn := by
  -- the walk after the connecting step
  have hmid : ∃ (s1 : ℕ) (x1 : Fin (s1 + 1) → CW S) (τ1 : Fin s1 → Fin T),
      Core S R Pk (n0 + 1) x1 τ1 ∧ x1 (Fin.last s1) = xn ∧ s1 ≤ 2 * A0.card + n0 ∧
      stepSum (aS S) x1 ≤ ∑ u ∈ range n0, S.rho (m + u) + 2 * (A0.card : ℝ) / eps ∧
      A0 ⊆ Cov S Bk x1 τ1 := by
    rcases hold with ⟨h0, hA0e⟩ | ⟨hn1, s0, x0, τ0, hC0, hs0, hst0, hcov0, hpiv0⟩
    · subst h0
      subst hA0e
      refine ⟨0, fun _ => xn, fun e => e.elim0, ⟨⟨hxnR, fun e => e.elim0⟩,
        fun a => a.elim0, fun e => e.elim0, fun e => e.elim0⟩, rfl, by simp, ?_, by simp⟩
      simp [stepSum]
    · obtain ⟨k, rfl⟩ : ∃ k, n0 = k + 1 := ⟨n0 - 1, by omega⟩
      have hp := (hpiv0 xn.1 hxnV).1
      have hhp := (hpiv0 xn.1 hxnV).2
      obtain ⟨s1, x1, τ1, hC1, hl1, hs1, hst1, hcov1⟩ :=
        connect S (Bk := Bk) hn1 (by omega) hC0 xn (by
          intro t ht
          rw [Finset.disjoint_left]
          intro c hcP hcD
          rw [mem_Dset] at hcD
          exact hcD (hp t ht c hcP))
      refine ⟨s1, x1, τ1, hC1, hl1, by omega, ?_, hcov0.trans hcov1⟩
      have : ∑ u ∈ range (k + 1), S.rho (m + u)
          = ∑ u ∈ range k, S.rho (m + u) + S.rho (m + k) := Finset.sum_range_succ _ _
      have hh : (hammingDist (x0 (Fin.last s0)).1 xn.1 : ℝ) ≤ S.rho (m + k) := by
        have := hhp
        simpa using this
      simp only [Nat.add_sub_cancel] at hst0
      linarith
  obtain ⟨s1, x1, τ1, hC1, hl1, hs1, hst1, hcov1⟩ := hmid
  obtain ⟨s2, x2, τ2, hC2, hl2, hs2, hst2, hcov2, hall2⟩ := trips S (R := R) (Pk := Pk) (Bk := Bk)
    (n := n0 + 1) (T := T) (by omega) hT Y hYX x1 τ1 hC1 (by
      intro y hy
      rw [hl1]
      refine ⟨hYne y hy, ?_⟩
      intro t ht
      rw [Finset.disjoint_left]
      intro c hcP hcD
      rw [mem_Dset] at hcD
      exact hcD (hVag y (hYV hy) t ht c hcP))
  refine ⟨s2, x2, τ2, hC2, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hl1] at hst2
    have hsum : ∑ y ∈ Y, (hammingDist xn.1 y : ℝ) ≤ (Y.card : ℝ) * ρi := by
      calc ∑ y ∈ Y, (hammingDist xn.1 y : ℝ) ≤ ∑ y ∈ Y, ρi :=
            Finset.sum_le_sum (fun y hy => hdiam y (hYV hy))
        _ = (Y.card : ℝ) * ρi := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : 2 * (Y.card : ℝ) * ρi ≤ 2 * ((A'.card : ℝ) - (A0.card : ℝ)) / eps := by
      rw [le_div_iff₀ heps]
      nlinarith
    have h2 : 2 * ((A'.card : ℝ) - (A0.card : ℝ)) / eps
        = 2 * (A'.card : ℝ) / eps - 2 * (A0.card : ℝ) / eps := by ring
    linarith
  · intro c hc
    by_cases hc0 : c ∈ A0
    · exact (hcov1.trans hcov2) hc0
    · obtain ⟨y, hyY, hcy⟩ := Finset.mem_biUnion.mp (hcover (Finset.mem_sdiff.mpr ⟨hc, hc0⟩))
      have := hall2 y hyY
      rw [hl1] at this
      exact this (Finset.mem_inter.mpr ⟨hcy, hAB hc⟩)
  · rw [hl2, hl1]

end LocalCount.Adaptive
