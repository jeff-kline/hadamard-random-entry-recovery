import LocalCount.Level.OneLevelHk
import LocalCount.Level.OneLevelLaw
import LocalCount.Level.OneLevelAnchors
import LocalCount.Level.OneLevelCostArith
import LocalCount.Level.OneLevelRound

/-!
# Proposition 3.1 (one level), proved (round 16)

`one_level_proved` has the statement of the pinned `one_level` (in `Level/Statements.lean`),
copied verbatim.  Proof: the law `μ` of `level_law_exists`; the `|S' \ S|` bound `sdiff_bound`;
the true row survives (`anchor_mem_outLists`); the `H_k(𝒞')` bound `hk_core` with the arithmetic
of `cost_arith`.

Constants: `a₀ = max 3 (max a₁ (1 + log (m0 + 1) / 10))` (`a₁` from `level_law_exists`,
`m0` from `LatticeFacts`), `C₂ = max (C₃ + 1 + C₆) C_A`.
Note: the hypothesis `∀ j ∈ S, A j = aS j` is not used.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

lemma log_three_gt_one : 1 < Real.log 3 := by
  have h := Real.exp_one_lt_d9
  have h3 : Real.exp 1 < 3 := by norm_num at h; linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).2 h3

lemma rpow_neg_nat (a : ℝ) (ha : 0 < a) (n : ℕ) : a ^ (-(n : ℝ)) = (a ^ n)⁻¹ := by
  rw [Real.rpow_neg ha.le, Real.rpow_natCast]

theorem one_level_proved :
    ∃ a₀ C₂ : ℝ, 3 ≤ a₀ ∧ ∀ (m t : ℕ) (P : RowProblem m t) (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let ε : ℝ := a ^ (-(6 : ℝ))
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ (S : Finset (Fin t)) (aS : Fin t → IVec m) (C : Fin t → Finset (IVec m)),
        (∀ i, i ∉ S → C i ⊆ K P aS S i) →
        ∃ μ : Law m, μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) ∧
          ∀ A : Fin t → IVec m, IsRealization P A → (∀ j ∈ S, A j = aS j) →
            let S' := round L A R μ ε S
            let C' := outLists L P A R μ ε S' C
            ((S' \ S).card : ℝ) ≤ C₂ * m * a ^ (-(4 : ℝ)) / Real.log m ∧
            (∀ i, i ∉ S' → A i ∈ C i → A i ∈ C' i) ∧
            Hk P S' C' k ≤ (1 + C₂ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
              C₂ * a ^ (-(1 : ℝ) / 3) := by
  obtain ⟨a₁, C₃, hlaw⟩ := level_law_exists L
  obtain ⟨CA, hCA⟩ := sdiff_bound L
  obtain ⟨C6, hC6pos, hC6⟩ := cost_arith (max L.Cnu 0) (le_max_right _ _)
  refine ⟨max 3 (max a₁ (1 + Real.log ((L.m0 : ℝ) + 1) / 10)), max (C₃ + 1 + C6) CA,
    le_max_left _ _, ?_⟩
  intro m t P k hk hu w a ha R ε c S aS C hC
  have hm2 : 2 ≤ m := P.two_le_m
  have hm1 : 1 ≤ m := by omega
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have ha3 : 3 ≤ a := le_trans (le_max_left _ _) ha
  have ha1' : a₁ ≤ a := le_trans ((le_max_left _ _).trans (le_max_right _ _)) ha
  have ha2' : 1 + Real.log ((L.m0 : ℝ) + 1) / 10 ≤ a :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) ha
  have ha0 : 0 < a := by linarith
  have ha1 : 1 ≤ a := by linarith
  have hu_pos : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hw_pos : 0 < w := mul_pos hk_pos hu_pos
  have hwu : (P.u : ℝ) ≤ w := le_mul_of_one_le_left hu_pos.le (by exact_mod_cast hk)
  have hmu : (m : ℝ) ^ ((9 : ℝ) / 10) ≤ w := hu.trans hwu
  have hmpow : 0 < (m : ℝ) ^ ((9 : ℝ) / 10) := Real.rpow_pos_of_pos hm0 _
  have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
  have hlmpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hale : a ≤ 1 + Real.log m / 10 := by
    have h1 : Real.exp 1 * m / w ≤ Real.exp 1 * m / (m : ℝ) ^ ((9 : ℝ) / 10) := by gcongr
    have h2 := Real.log_le_log (by positivity) h1
    have h3 : Real.log (Real.exp 1 * m / (m : ℝ) ^ ((9 : ℝ) / 10)) = 1 + Real.log m / 10 := by
      rw [Real.log_div (by positivity) hmpow.ne', Real.log_mul (Real.exp_pos 1).ne' hm0.ne',
        Real.log_exp, Real.log_rpow hm0]
      ring
    calc a = Real.log (Real.exp 1 * m / w) := rfl
      _ ≤ _ := h2
      _ = _ := h3
  have hmm0 : (L.m0 : ℝ) + 1 ≤ m := by
    have h1 : Real.log ((L.m0 : ℝ) + 1) ≤ Real.log m := by linarith
    exact (Real.log_le_log_iff (by positivity) hm0).1 h1
  have hm0le : L.m0 ≤ m := by
    have : (L.m0 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hRge : 2 ≤ R := by show 2 ≤ 2 * a ^ 2; nlinarith
  have hR1 : 1 ≤ R := by linarith
  have hlog3m : a ≤ Real.log (3 * (m : ℝ)) := by
    have h1 : Real.log (3 * (m : ℝ)) = Real.log 3 + Real.log m :=
      Real.log_mul (by norm_num) hm0.ne'
    have h2 := log_three_gt_one
    linarith
  have hRle : R ≤ 2 * Real.log (3 * (m : ℝ)) ^ 2 := by
    show 2 * a ^ 2 ≤ 2 * Real.log (3 * (m : ℝ)) ^ 2
    have := pow_le_pow_left₀ ha0.le hlog3m 2
    linarith
  have hε0 : 0 < ε := Real.rpow_pos_of_pos ha0 _
  have hε2 : ε ≤ 1 / 2 := by
    have e : ε = (a ^ 6)⁻¹ := by
      show a ^ (-(6 : ℝ)) = (a ^ 6)⁻¹
      rw [Real.rpow_neg ha0.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e]
    have h1 : (3 : ℝ) ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ (by norm_num) ha3 6
    calc (a ^ 6)⁻¹ ≤ ((3 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) h1
      _ ≤ 1 / 2 := by norm_num
  have hβ : 0 < a ^ (-(3 : ℝ)) := Real.rpow_pos_of_pos ha0 _
  have hεβ : ε ≤ a ^ (-(3 : ℝ)) * a ^ (-(3 : ℝ)) := by
    show a ^ (-(6 : ℝ)) ≤ _
    rw [← Real.rpow_add ha0]
    norm_num
  have hθpos : (0 : ℝ) < (m : ℝ) ^ ((4 : ℝ) / 5) := Real.rpow_pos_of_pos hm0 _
  have hlogε : Real.log ε = -6 * Real.log a := Real.log_rpow ha0 _
  have hν : 0 ≤ max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4 := by
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hm0.le _)) (by positivity)
  have hcat : ∀ W' : Sub m, (classesMod ((box m m).filter fun x =>
      normSq x ≤ m ∧ CheapWith L.Phi L.U R W' x) (orth (L.U R W')) : ℝ) ≤
        Real.exp (max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4) := by
    intro W'
    refine (L.cheap_classes hm0le R hRge hRle W').trans (Real.exp_le_exp.2 ?_)
    have hx : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    have hy : 0 ≤ Real.log (3 * (m : ℝ)) ^ 4 := by positivity
    have := le_max_left L.Cnu 0
    gcongr
  -- the law
  obtain ⟨μ, hμmean, hμlaw⟩ := hlaw m t P S aS C hC k hk hu ha1'
  refine ⟨μ, hμmean, ?_⟩
  intro A hA hAS S' C'
  have hq0 : 0 ≤ a ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg ha0.le _
  have hP0 : 0 ≤ Hk P S C (k * c) := by
    unfold Hk
    exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  refine ⟨?_, fun i hi hCi => anchor_mem_outLists L P A hA R μ ε S C i hi hCi, ?_⟩
  · -- the number of new anchors
    have h1 := hCA m t hm2 A μ S a ha3 hμmean
    have h2 : CA ≤ max (C₃ + 1 + C6) CA := le_max_right _ _
    refine h1.trans ?_
    gcongr
  · -- the Hk bound
    have hcore := hk_core L P S aS C hC k hk A R ε (a ^ (-(3 : ℝ))) ((m : ℝ) ^ ((4 : ℝ) / 5))
      (max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4)
      ((1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) + (C₃ + 1) * a ^ (-(1 : ℝ) / 3))
      μ hR1 hε0 hε2 hβ hεβ hθpos hν hcat hμlaw S' rfl C' rfl
    have hcost := hC6 m t P.u k a hm2 P.t_le_m hu hk ha3 hale
    rw [hlogε] at hcore
    have hkupos : (0 : ℝ) < k * P.u := mul_pos hk_pos hu_pos
    have hlog : Real.log (Ysums P S' C' k).card ≤
        ((1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
          (C₃ + 1) * a ^ (-(1 : ℝ) / 3) + C6 / a) * (k * P.u) := by
      have e : C6 * (k * P.u) / a = C6 / a * (k * P.u) := by ring
      have hcost' : (k : ℝ) * Real.log (2 * ((t : ℝ) + 1)) +
          k * ((m : ℝ) / (m : ℝ) ^ ((4 : ℝ) / 5) * (max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) *
            Real.log (3 * (m : ℝ)) ^ 4 - -6 * Real.log a)) ≤ C6 / a * (k * P.u) := by
        rw [← e]
        have : max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4 - -6 * Real.log a
            = max L.Cnu 0 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * (m : ℝ)) ^ 4 +
              6 * Real.log a := by ring
        rw [this]
        exact hcost
      nlinarith
    have hHk : Hk P S' C' k ≤ (1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
        (C₃ + 1) * a ^ (-(1 : ℝ) / 3) + C6 / a := by
      have e : Hk P S' C' k = Real.log (Ysums P S' C' k).card / (k * P.u) := rfl
      rw [e, div_le_iff₀ hkupos]
      exact hlog
    have hinv : C6 / a ≤ C6 * a ^ (-(1 : ℝ) / 3) := by
      have h1 : a ^ (-(1 : ℝ)) ≤ a ^ (-(1 : ℝ) / 3) :=
        Real.rpow_le_rpow_of_exponent_le ha1 (by norm_num)
      have h2 : a ^ (-(1 : ℝ)) = a⁻¹ := Real.rpow_neg_one a
      rw [h2] at h1
      calc C6 / a = C6 * a⁻¹ := by rw [div_eq_mul_inv]
        _ ≤ C6 * a ^ (-(1 : ℝ) / 3) := mul_le_mul_of_nonneg_left h1 hC6pos.le
    have hC2 : C₃ + 1 + C6 ≤ max (C₃ + 1 + C6) CA := le_max_left _ _
    have hC2' : C₃ + 1 ≤ max (C₃ + 1 + C6) CA := by linarith
    have hfin : (1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
        (C₃ + 1) * a ^ (-(1 : ℝ) / 3) + C6 * a ^ (-(1 : ℝ) / 3) ≤
        (1 + max (C₃ + 1 + C6) CA * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
          max (C₃ + 1 + C6) CA * a ^ (-(1 : ℝ) / 3) := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hC2') hq0) hP0,
        mul_nonneg (sub_nonneg.2 hC2) hq0]
    linarith

end LocalCount.Level
