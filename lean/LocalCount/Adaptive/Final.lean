import LocalCount.Defs
import LocalCount.Adaptive.Defs
import LocalCount.Adaptive.Concrete
import LocalCount.Adaptive.Cost

/-!
# Theorem 1.9: final assembly (M4)

`adaptive_identification_main` has exactly the statement of `LocalCount.Adaptive.adaptive_identification`
(which is proved from it in `LocalCount/Adaptive.lean`).
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

section aux
open Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma epsC_le (j : ℕ) : epsC j ≤ 1 / 32 := by
  unfold epsC
  have h : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    nlinarith
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

lemma epsC_succ (m : ℕ) : epsC m ≤ 4 * epsC (m + 1) := by
  unfold epsC
  push_cast
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have e : 4 * (1 / (32 * ((m : ℝ) + 1 + 1) ^ 2)) = 1 / (8 * ((m : ℝ) + 1 + 1) ^ 2) := by
    field_simp
    ring
  rw [e]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

lemma aux_concrete (X : Finset (ι → Bool)) (lam : ℝ) (Δ : ℕ) (hlam : 0 < lam) (hΔ : 1 ≤ Δ)
    (hDl : Δ ≤ Fintype.card ι)
    (hmin : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y)
    (hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2)
    (hlD : Real.log 2 ≤ lam * (Δ : ℝ)) : Aux (concrete X lam Δ hlam hΔ hmin hX) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact epsC_pos
  · intro j hj
    have h := Nat.find_min (qC_ex hlam) hj
    show qC lam j = 16 * lam / epsC j
    unfold qC
    exact min_eq_right (not_le.mp h).le
  · intro j _
    show qC lam j ≤ 16 * lam / epsC j
    exact min_le_right _ _
  · show epsC 0 = 1 / 32
    unfold epsC
    norm_num
  · exact epsC_le
  · exact epsC_succ
  · exact hlD
  · show (Δ : ℝ) * 2 ^ (Nat.log 2 (Fintype.card ι / Δ) + 1 - 1) ≤ (Fintype.card ι : ℝ)
    rw [Nat.add_sub_cancel]
    have hpos : 0 < Fintype.card ι / Δ := Nat.div_pos hDl hΔ
    have h1 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hpos)
    have h2 : Δ * 2 ^ Nat.log 2 (Fintype.card ι / Δ) ≤ Fintype.card ι :=
      le_trans (Nat.mul_le_mul_left Δ h1) (Nat.mul_div_le _ _)
    exact_mod_cast h2

lemma exists_dmin (X : Finset (ι → Bool)) (h2 : 2 ≤ X.card) :
    ∃ D : ℕ, (∃ x ∈ X, ∃ y ∈ X, x ≠ y ∧ hammingDist x y = D) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → D ≤ hammingDist x y := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
  have hne : (X.offDiag.image (fun p => hammingDist p.1 p.2)).Nonempty :=
    ⟨hammingDist x y, Finset.mem_image.mpr
      ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩⟩
  refine ⟨(X.offDiag.image (fun p => hammingDist p.1 p.2)).min' hne, ?_, ?_⟩
  · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    obtain ⟨hp1, hp2, hp3⟩ := Finset.mem_offDiag.mp hp
    exact ⟨p.1, hp1, p.2, hp2, hp3, hpe⟩
  · intro a ha b hb hab
    exact Finset.min'_le _ _
      (Finset.mem_image.mpr ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩, rfl⟩)

/-- Nearest neighbour: `λ D ≥ log 2` for a pair of codewords at distance `D`. -/
lemma lam_dmin (X : Finset (ι → Bool)) (lam : ℝ)
    (hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2)
    {x y : ι → Bool} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) :
    Real.log 2 ≤ lam * (hammingDist x y : ℝ) := by
  have hyx : y ∈ X.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
  have h4 : Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2 :=
    le_trans (Finset.single_le_sum
      (f := fun z => Real.exp (-(lam * (hammingDist x z : ℝ))))
      (fun _ _ => (Real.exp_pos _).le) hyx) (hX x hx)
  have h5 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_exp, one_div, Real.log_inv] at h5
  linarith

end aux

theorem adaptive_identification_main :
    ∃ K : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset (ι → Bool)) (p : ℝ) (Δ : ℕ),
      2 ≤ X.card → 0 < p → p ≤ 1 → 1 ≤ Δ →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y) →
      (∀ x ∈ X, ∑ y ∈ X.erase x, (1 - p) ^ hammingDist x y ≤ 1 / 2) →
      ∃ S : Strategy ι, ∀ x ∈ X, S.result x = x ∧
        (S.cost x : ℝ) ≤ K * p * Fintype.card ι ∧
        S.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 := by
  refine ⟨1188, ?_⟩
  intro ι _ _ X p Δ hX2 hp0 hp1 hΔ1 hmin hsum
  classical
  by_cases hp : 1 / 2 < p
  · refine ⟨Strategy.ask Finset.univ
      (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩)), ?_⟩
    intro x hx
    have hc : (Strategy.ask (Finset.univ : Finset ι)
        (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩))).cost x
        = Fintype.card ι := by
      simp [Strategy.cost]
    have hrd : (Strategy.ask (Finset.univ : Finset ι)
        (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩))).rounds x = 1 := by
      simp [Strategy.rounds]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | simp [Strategy.result]
    · rw [hc]
      have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith
    · rw [hrd]
      calc 1 ≤ 2 ^ 2 := by norm_num
        _ ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  · push_neg at hp
    have h1p : 0 < 1 - p := by linarith
    have h1p1 : 1 - p < 1 := by linarith
    obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = -Real.log (1 - p) := ⟨_, rfl⟩
    have hlam : 0 < lam := by
      rw [hlamdef]
      have := Real.log_neg h1p h1p1
      linarith
    have hpow : ∀ d : ℕ, (1 - p) ^ d = Real.exp (-(lam * (d : ℝ))) := by
      intro d
      rw [← Real.exp_log h1p, ← Real.exp_nat_mul]
      congr 1
      rw [hlamdef]
      ring
    have hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2 := by
      intro x hx
      refine le_trans (le_of_eq ?_) (hsum x hx)
      apply Finset.sum_congr rfl
      intro y _
      rw [hpow]
    have hlam2p : lam ≤ 2 * p := by
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1p)
      rw [Real.log_inv] at hlog
      have hinv : (1 - p)⁻¹ ≤ 1 + 2 * p := by
        rw [← one_div, div_le_iff₀ h1p]
        nlinarith [mul_nonneg hp0.le (by linarith : (0 : ℝ) ≤ 1 - 2 * p)]
      rw [hlamdef]
      linarith
    obtain ⟨D, ⟨x0, hx0, y0, hy0, hxy0, hD0⟩, hDmin⟩ := exists_dmin X hX2
    have hΔD : Δ ≤ D := by
      rw [← hD0]; exact hmin x0 hx0 y0 hy0 hxy0
    have hD1 : 1 ≤ D := le_trans hΔ1 hΔD
    have hDl : D ≤ Fintype.card ι := by
      rw [← hD0]; exact hammingDist_le_card_fintype
    have hlD : Real.log 2 ≤ lam * (D : ℝ) := by
      have := lam_dmin X lam hX hx0 hy0 hxy0
      rw [hD0] at this
      exact this
    obtain ⟨T, hT⟩ := identify_cost (concrete X lam D hlam hD1 hDmin hX)
      (aux_concrete X lam D hlam hD1 hDl hDmin hX hlD)
    refine ⟨T, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hT x hx
    refine ⟨h1, ?_, ?_⟩
    · have hl0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      have : (concrete X lam D hlam hD1 hDmin hX).lam = lam := rfl
      rw [this] at h2
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p - lam) hl0]
    · have hlog : Nat.log 2 (Fintype.card ι / D) ≤ Nat.log 2 (Fintype.card ι / Δ) :=
        Nat.log_mono_right (Nat.div_le_div_left hΔD (by omega))
      have : (concrete X lam D hlam hD1 hDmin hX).H = Nat.log 2 (Fintype.card ι / D) + 1 := rfl
      rw [this] at h3
      exact le_trans h3 (Nat.pow_le_pow_left (by omega) 2)

end LocalCount.Adaptive
