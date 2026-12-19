import LocalCount.DecisionTree.Count
import LocalCount.Adaptive.Theorem

/-!
# Corollary 7.5: identification of decision trees from membership queries

Uses `LocalCount.Adaptive.adaptive_identification` (Theorem 1.9, placeholder-free).
-/

open Finset

noncomputable section

namespace LocalCount.DecisionTree

variable {m : ℕ}

/-- `⌊2^{t+1} μ(f, g)⌋`. -/
def kk (m t : ℕ) (f g : (Fin m → Bool) → Bool) : ℕ := 2 ^ (t + 1) * hammingDist f g / 2 ^ m

theorem term_bound (t : ℕ) (L p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpL : p * 2 ^ m = 2 ^ (t + 1) * L) (d k : ℕ) (hk : k * 2 ^ m ≤ 2 ^ (t + 1) * d) :
    (1 - p) ^ d ≤ ((Real.exp L)⁻¹) ^ k := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have h0 : 0 ≤ 1 - p := by linarith
  have h2 : (1 - p) ^ d ≤ (Real.exp (-p)) ^ d := pow_le_pow_left₀ h0 h1 d
  have h3 : (Real.exp (-p)) ^ d = Real.exp (-(p * d)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hk' : (k : ℝ) * 2 ^ m ≤ 2 ^ (t + 1) * d := by exact_mod_cast hk
  have e : (k : ℝ) * L * 2 ^ (t + 1) = k * (p * 2 ^ m) := by
    rw [hpL]; ring
  have h4 : (k : ℝ) * (p * 2 ^ m) ≤ (p * d) * 2 ^ (t + 1) := by
    calc (k : ℝ) * (p * 2 ^ m) = p * (k * 2 ^ m) := by ring
      _ ≤ p * (2 ^ (t + 1) * d) := mul_le_mul_of_nonneg_left hk' hp0.le
      _ = (p * d) * 2 ^ (t + 1) := by ring
  have h5 : (k : ℝ) * L ≤ p * d := by
    have : (k : ℝ) * L * 2 ^ (t + 1) ≤ (p * d) * 2 ^ (t + 1) := by rw [e]; exact h4
    exact le_of_mul_le_mul_right this (by positivity)
  have h6 : Real.exp (-(p * d)) ≤ Real.exp (-(k * L)) := Real.exp_le_exp.2 (by linarith)
  have h7 : Real.exp (-(k * L)) = ((Real.exp L)⁻¹) ^ k := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]
    congr 1
    ring
  calc (1 - p) ^ d ≤ (Real.exp (-p)) ^ d := h2
    _ = Real.exp (-(p * d)) := h3
    _ ≤ Real.exp (-(k * L)) := h6
    _ = ((Real.exp L)⁻¹) ^ k := h7

theorem sum_bound (hm : 1 ≤ m) (t : ℕ) (L p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hpL : p * 2 ^ m = 2 ^ (t + 1) * L) (hexp : Real.exp L = 4 * (6 * (m : ℝ)) ^ t)
    (f : (Fin m → Bool) → Bool) (hf : f ∈ DT m t) :
    ∑ g ∈ (DT m t).erase f, (1 - p) ^ hammingDist f g ≤ 1 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hM : 0 < 2 ^ m := by positivity
  have hmaps : ∀ g ∈ (DT m t).erase f, kk m t f g ∈ Finset.Ico 2 (2 ^ (t + 1) + 1) := by
    intro g hg
    rw [Finset.mem_erase] at hg
    obtain ⟨hgf, hgD⟩ := hg
    have hd := dt_dist_aux hf hgD (Ne.symm hgf)
    rw [Finset.mem_Ico]
    unfold kk
    constructor
    · rw [Nat.le_div_iff_mul_le hM]
      have : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
      rw [this]
      nlinarith [hd]
    · have hle : hammingDist f g ≤ 2 ^ m := by
        have := hammingDist_le_card_fintype (x := f) (y := g)
        rwa [card_cube] at this
      have h1 : 2 ^ (t + 1) * hammingDist f g ≤ 2 ^ (t + 1) * 2 ^ m := Nat.mul_le_mul_left _ hle
      have : 2 ^ (t + 1) * hammingDist f g / 2 ^ m ≤ 2 ^ (t + 1) :=
        Nat.div_le_of_le_mul (by linarith)
      omega
  have hX : (6 * (m : ℝ)) ^ t ≠ 0 := by positivity
  calc ∑ g ∈ (DT m t).erase f, (1 - p) ^ hammingDist f g
      = ∑ k ∈ Finset.Ico 2 (2 ^ (t + 1) + 1),
          ∑ g ∈ ((DT m t).erase f).filter (fun g => kk m t f g = k), (1 - p) ^ hammingDist f g :=
        (Finset.sum_fiberwise_of_maps_to hmaps (fun g => (1 - p) ^ hammingDist f g)).symm
    _ ≤ ∑ k ∈ Finset.Ico 2 (2 ^ (t + 1) + 1), ((1 : ℝ) / 2) ^ k := by
        apply Finset.sum_le_sum
        intro k _
        have hcard : (((DT m t).erase f).filter (fun g => kk m t f g = k)).card ≤
            (2 * (6 * m) ^ t) ^ k := by
          refine le_trans (Finset.card_le_card ?_) (count_nat hm t f k)
          intro g hg
          rw [Finset.mem_filter, Finset.mem_erase] at hg
          unfold N
          rw [Finset.mem_filter]
          refine ⟨hg.1.2, ?_⟩
          have hkk := hg.2
          unfold kk at hkk
          have a := Nat.div_add_mod (2 ^ (t + 1) * hammingDist f g) (2 ^ m)
          have b := Nat.mod_lt (2 ^ (t + 1) * hammingDist f g) hM
          rw [hkk] at a
          nlinarith
        have hterm : ∀ g ∈ ((DT m t).erase f).filter (fun g => kk m t f g = k),
            (1 - p) ^ hammingDist f g ≤ ((Real.exp L)⁻¹) ^ k := by
          intro g hg
          rw [Finset.mem_filter] at hg
          apply term_bound t L p hp0 hp1 hpL
          have := Nat.div_mul_le_self (2 ^ (t + 1) * hammingDist f g) (2 ^ m)
          have h2 := hg.2
          unfold kk at h2
          rw [h2] at this
          exact this
        calc ∑ g ∈ ((DT m t).erase f).filter (fun g => kk m t f g = k), (1 - p) ^ hammingDist f g
            ≤ ∑ g ∈ ((DT m t).erase f).filter (fun g => kk m t f g = k), ((Real.exp L)⁻¹) ^ k :=
              Finset.sum_le_sum hterm
          _ = (((DT m t).erase f).filter (fun g => kk m t f g = k)).card * ((Real.exp L)⁻¹) ^ k := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (6 * (m : ℝ)) ^ t) ^ k * ((Real.exp L)⁻¹) ^ k := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact_mod_cast hcard
          _ = (1 / 2) ^ k := by
              rw [← mul_pow, hexp]
              congr 1
              rw [← div_eq_mul_inv, div_eq_iff (by positivity)]
              ring
    _ ≤ 1 / 2 := by
        refine (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)).trans ?_
        norm_num

/-- **Corollary 7.5** (proof). -/
theorem dt_identification_aux :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m t : ℕ, 1 ≤ m → 1 ≤ t →
      ∃ S : Adaptive.Strategy (Fin m → Bool), ∀ f ∈ DT m t, S.result f = f ∧
        (S.cost f : ℝ) ≤ min ((2 : ℝ) ^ m)
          ((2 : ℝ) ^ (t + 1) * K * (t * Real.log (6 * m) + Real.log 4)) ∧
        S.rounds f ≤ (t + 2) ^ 2 := by
  obtain ⟨K0, hK0⟩ := Adaptive.adaptive_identification
  refine ⟨max K0 1, le_max_right _ _, ?_⟩
  intro m t hm ht
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max K0 1 := ⟨_, rfl⟩
  rw [← hKdef]
  have hK1 : 1 ≤ K := by rw [hKdef]; exact le_max_right _ _
  have hK0K : K0 ≤ K := by rw [hKdef]; exact le_max_left _ _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlog6 : 0 < Real.log (6 * (m : ℝ)) := Real.log_pos (by linarith)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (t : ℝ) * Real.log (6 * (m : ℝ)) + Real.log 4 := ⟨_, rfl⟩
  rw [← hLdef]
  have hL : 0 < L := by
    have := mul_pos (by linarith : (0 : ℝ) < t) hlog6
    rw [hLdef]; linarith
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 ^ (t + 1) * L / 2 ^ m := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  have hpL : p * 2 ^ m = 2 ^ (t + 1) * L := by rw [hp]; field_simp
  have hexp : Real.exp L = 4 * (6 * (m : ℝ)) ^ t := by
    rw [hLdef, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity),
      Real.exp_log (by norm_num)]
    ring
  have e : (2 : ℝ) ^ (t + 1) * K * L = (K * p) * 2 ^ m := by
    calc (2 : ℝ) ^ (t + 1) * K * L = K * (2 ^ (t + 1) * L) := by ring
      _ = K * (p * 2 ^ m) := by rw [hpL]
      _ = (K * p) * 2 ^ m := by ring
  by_cases hcase : 1 ≤ K * p
  · -- query everything in one round
    refine ⟨.ask Finset.univ (fun a => .done (fun i => a ⟨i, Finset.mem_univ i⟩)), ?_⟩
    intro f hf
    have hc : (Adaptive.Strategy.ask Finset.univ
        (fun a : (Finset.univ : Finset (Fin m → Bool)) → Bool =>
          Adaptive.Strategy.done (fun i => a ⟨i, Finset.mem_univ i⟩))).cost f = 2 ^ m := by
      simp [Adaptive.Strategy.cost, card_cube]
    have hr : (Adaptive.Strategy.ask Finset.univ
        (fun a : (Finset.univ : Finset (Fin m → Bool)) → Bool =>
          Adaptive.Strategy.done (fun i => a ⟨i, Finset.mem_univ i⟩))).rounds f = 1 := by
      simp [Adaptive.Strategy.rounds]
    refine ⟨?_, ?_, ?_⟩
    · first | rfl | simp [Adaptive.Strategy.result]
    · rw [hc]
      push_cast
      refine le_min le_rfl ?_
      rw [e]
      exact le_mul_of_one_le_left hP.le hcase
    · rw [hr]
      exact Nat.one_le_pow _ _ (by omega)
  · push_neg at hcase
    have hp1 : p ≤ 1 := by nlinarith
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℕ, Δ = max 1 (2 ^ m / 2 ^ t) := ⟨_, rfl⟩
    have hΔ1 : 1 ≤ Δ := by rw [hΔ]; exact le_max_left _ _
    have hΔq : 2 ^ m / 2 ^ t ≤ Δ := by rw [hΔ]; exact le_max_right _ _
    have hconst0 : (fun _ : Fin m → Bool => false) ∈ DT m t :=
      mem_DT.2 ⟨.leaf false, by simp [DTree.depth], by funext x; simp [DTree.eval]⟩
    have hconst1 : (fun _ : Fin m → Bool => true) ∈ DT m t :=
      mem_DT.2 ⟨.leaf true, by simp [DTree.depth], by funext x; simp [DTree.eval]⟩
    have hne01 : (fun _ : Fin m → Bool => false) ≠ (fun _ => true) := by
      intro h
      have := congrFun h (fun _ => false)
      simp at this
    have hcard2 : 2 ≤ (DT m t).card := by
      have := Finset.one_lt_card.2 ⟨_, hconst0, _, hconst1, hne01⟩
      omega
    have hdist : ∀ x ∈ DT m t, ∀ y ∈ DT m t, x ≠ y → Δ ≤ hammingDist x y := by
      intro x hx y hy hxy
      have h := dt_dist_aux hx hy hxy
      have hpos : 0 < hammingDist x y := hammingDist_pos.2 hxy
      rw [hΔ]
      exact max_le hpos (Nat.div_le_of_le_mul h)
    have hsum : ∀ x ∈ DT m t, ∑ y ∈ (DT m t).erase x, (1 - p) ^ hammingDist x y ≤ 1 / 2 :=
      fun x hx => sum_bound hm t L p hp0 hp1 hpL hexp x hx
    obtain ⟨S, hS⟩ := hK0 (ι := Fin m → Bool) (DT m t) p Δ hcard2 hp0 hp1 hΔ1 hdist hsum
    refine ⟨S, fun f hf => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hS f hf
    rw [card_cube] at h2 h3
    push_cast at h2
    refine ⟨h1, ?_, ?_⟩
    · have hle : K0 * p * 2 ^ m ≤ K * p * 2 ^ m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK0K hp0.le) hP.le
      refine le_min ?_ ?_
      · have : K * p * 2 ^ m < 1 * 2 ^ m := mul_lt_mul_of_pos_right hcase hP
        linarith
      · rw [e]
        linarith
    · have hlog : Nat.log 2 (2 ^ m / Δ) ≤ t := by
        by_cases hn : 2 ^ m / Δ = 0
        · rw [hn]; simp
        · have hpl := Nat.pow_log_le_self 2 hn
          have hlt : 2 ^ m / Δ < 2 ^ (t + 1) := by
            rw [Nat.div_lt_iff_lt_mul (by omega)]
            have hM2 : 0 < 2 ^ t := by positivity
            have a := Nat.div_add_mod (2 ^ m) (2 ^ t)
            have b := Nat.mod_lt (2 ^ m) hM2
            have hq : 2 ^ m / 2 ^ t + 1 ≤ 2 * Δ := by omega
            have := Nat.mul_le_mul_left (2 ^ t) hq
            have e2 : 2 ^ (t + 1) = 2 ^ t * 2 := by ring
            rw [e2]
            nlinarith
          by_contra hc
          push_neg at hc
          have : 2 ^ (t + 1) ≤ 2 ^ (Nat.log 2 (2 ^ m / Δ)) := Nat.pow_le_pow_right (by norm_num) hc
          omega
      exact h3.trans (Nat.pow_le_pow_left (by omega) 2)

end LocalCount.DecisionTree
