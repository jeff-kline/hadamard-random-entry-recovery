import LocalCount.Level.Bundle
import LocalCount.Level.EntropyAlgebra
import LocalCount.Level.ZNorm

/-!
# Lemma 3.2 (entropy experiment): the proof (round 14, plan items E3d bundling and E5)

`entropy_experiment_proved` has exactly the type of the pinned `entropy_experiment` (checked by
`entropy_experiment_agrees`). It is not used by `Level/Statements.lean`, because the proof depends on
`TypeDist`, which `Level/Statements.lean` defines (delegating from that file would make a cycle).

Proof outline, following the paper: the bundled bound `c ∑ ν log |τ| ≤ M1 + … + M8`
(`Experiment.bundle_bound`) with the choices `bad = ¬ Good`, `D = Dset ν (e^{-a/4}/c)`,
`ρ₀ = e^{-a/8}`, `λ = log a` and `s = 3 (1 + L)/√a`, then the cost lemmas of `Alg`
(real-variable algebra) and `Alg.final_alg`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

theorem entropy_experiment_proved :
    ∃ a₀ C₃ : ℝ, ∀ (m t : ℕ) (P : RowProblem m t) (S : Finset (Fin t)) (aS : Fin t → IVec m)
      (C : Fin t → Finset (IVec m)), (∀ i, i ∉ S → C i ⊆ K P aS S i) → ∀ (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let β : ℝ := a ^ (-(3 : ℝ))
      let d₀ : ℝ := k * (m : ℝ) ^ ((4 : ℝ) / 5)
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ ν : TypeDist (Zset P S C) k P.u,
        (∀ J : Finset (Fin m), (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4) →
          (∑ τ ∈ ν.supp, if τ.Good L R β d₀ J then 0 else ν.wt τ) ≤ β) →
        (∑ τ ∈ ν.supp, ν.wt τ * τ.rate) ≤
          (1 + C₃ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) + C₃ * a ^ (-(1 : ℝ) / 3) := by
  have hc1nn : 0 ≤ c1 := by unfold c1; positivity
  obtain ⟨a₀, C₃, ha₀, hfin⟩ := Alg.final_alg c1 hc1nn
  refine ⟨a₀, C₃, ?_⟩
  intro m t P S aS C hC k hk hu w a ha R β d₀ c ν hν
  have hw : w = (k : ℝ) * P.u := rfl
  have hadef : a = Real.log (Real.exp 1 * m / w) := rfl
  have hRdef : R = 2 * a ^ 2 := rfl
  have hβdef : β = a ^ (-(3 : ℝ)) := rfl
  have hd₀def : d₀ = k * (m : ℝ) ^ ((4 : ℝ) / 5) := rfl
  have hcdef : c = ⌊Real.exp (a / 2)⌋₊ := rfl
  clear_value c d₀ β R a w
  subst hw
  -- numerical facts
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast P.two_le_m
  have hm0 : (0 : ℝ) < m := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hk0 : (0 : ℝ) < k := by linarith
  have hu0 : (0 : ℝ) < P.u := by linarith
  have hw0 : (0 : ℝ) < (k : ℝ) * P.u := mul_pos hk0 hu0
  have hwne : (k : ℝ) * P.u ≠ 0 := hw0.ne'
  have ha12 : 12 ≤ a := le_trans ha₀ ha
  have ha0 : 0 < a := by linarith
  have hexp : Real.exp a = Real.exp 1 * m / ((k : ℝ) * P.u) := by
    rw [hadef]
    exact Real.exp_log (div_pos (mul_pos (Real.exp_pos 1) hm0) hw0)
  have hm' : Real.exp a * ((k : ℝ) * P.u) = Real.exp 1 * m := by
    rw [hexp]; field_simp
  obtain ⟨hY, hau⟩ := Alg.a_le_aux (w := (k : ℝ) * P.u) hk1 hu1 rfl hm' hm2 hu
  have hE1 : (1 : ℝ) ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith)
  have hc1' : 1 ≤ c := by
    rw [hcdef]; exact Nat.le_floor (by exact_mod_cast hE1)
  have hcR1 : (1 : ℝ) ≤ c := by exact_mod_cast hc1'
  have hc2 : (c : ℝ) ≤ Real.exp (a / 2) := by
    rw [hcdef]; exact Nat.floor_le (by linarith [Real.exp_pos (a / 2)])
  have hc3 : Real.exp (a / 2) ≤ 2 * c := by
    have := Nat.lt_floor_add_one (Real.exp (a / 2))
    rw [← hcdef] at this
    linarith
  have hEnv : Alg.Env a ((k : ℝ) * P.u) (k : ℝ) (P.u : ℝ) (m : ℝ) (c : ℝ) :=
    ⟨ha12, hk1, hu1, rfl, hm', hm2, hcR1, hc2, hc3, hau, hY, hu⟩
  obtain ⟨y, hya⟩ : ∃ y : ℝ, a * y = 1 := ⟨a⁻¹, mul_inv_cancel₀ ha0.ne'⟩
  have hy0 := hEnv.y_pos hya
  have hy12 := hEnv.y_le hya
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = a ^ (-(1 : ℝ) / 3) := ⟨_, rfl⟩
  have hβ' : β = y ^ 3 := Alg.beta_eq ha0 hya hβdef
  have hβpos : 0 < β := by rw [hβ']; exact pow_pos hy0 3
  -- the quantities of the experiment
  obtain ⟨LL, hLLdef⟩ : ∃ LL : ℝ, LL = ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) :=
    ⟨_, rfl⟩
  have hLL0 : 0 ≤ LL := by
    rw [hLLdef]
    exact Finset.sum_nonneg (fun τ _ => mul_nonneg (ν.nonneg τ) (Real.log_natCast_nonneg _))
  obtain ⟨Pk, hPkdef⟩ : ∃ Pk : ℝ, Pk = Hk P S C (k * c) := ⟨_, rfl⟩
  have hPk0 : 0 ≤ Pk := by
    rw [hPkdef]; unfold Hk
    exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
  have hrate : ∑ τ ∈ ν.supp, ν.wt τ * τ.rate = LL / ((k : ℝ) * P.u) := by
    rw [hLLdef, Finset.sum_div]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    unfold TypeT.rate
    ring
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = 3 * (1 + LL / ((k : ℝ) * P.u)) / Real.sqrt a :=
    ⟨_, rfl⟩
  have hL0 : 0 ≤ LL / ((k : ℝ) * P.u) := div_nonneg hLL0 hw0.le
  have hs_pos : 0 < s := by
    rw [hsdef]
    exact div_pos (by linarith) (Real.sqrt_pos.mpr ha0)
  have hLw : ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (1 / Real.exp (-(a / 8))) * ((k : ℝ) * P.u) * s ^ 2 := by
    rw [← hLLdef]
    exact Alg.hLw_alg (L := LL / ((k : ℝ) * P.u)) ha0 hw0 rfl hL0 hsdef
  -- hypotheses of the bundle
  have hlam0 : 0 < Real.log a := Real.log_pos (by linarith)
  have hcpos : (0 : ℝ) < c := by linarith
  have hs3 : 0 < (c : ℝ) * ((k : ℝ) * P.u) * Real.exp (-(a / 4)) :=
    mul_pos (mul_pos hcpos hw0) (Real.exp_pos _)
  have hs5 : 0 < 2 * β * (k : ℝ) * P.u := mul_pos (mul_pos (mul_pos (by norm_num) hβpos) hk0) hu0
  have hβle : β ≤ 1 / 2 := by rw [hβ']; exact Alg.pow3_le hy0 hy12
  have hwm : (k : ℝ) * P.u ≤ m := hEnv.w_le_m
  have hs5m : 2 * β * (k : ℝ) * P.u ≤ m := by
    calc 2 * β * (k : ℝ) * P.u = (2 * β) * ((k : ℝ) * P.u) := by ring
      _ ≤ 1 * ((k : ℝ) * P.u) := mul_le_mul_of_nonneg_right (by linarith) hw0.le
      _ ≤ m := by rw [one_mul]; exact hwm
  have hd0 : 0 ≤ d₀ := by
    rw [hd₀def]; exact mul_nonneg hk0.le (Real.rpow_nonneg hm0.le _)
  have hR1 : 1 < R := by rw [hRdef]; nlinarith
  have hZ := l1_Zset_le P S aS C hC
  have hw1 : 1 ≤ (k : ℝ) * P.u := hEnv.w_ge
  have hB := Experiment.bundle_bound L (ν := ν) (c := c) (by omega) ha0 hR1 hd0 hZ hν hw1 hwm
    hs3 hEnv.s3_le hs5 hs5m hlam0 hs_pos hLw (fun τ J => ¬ τ.Good L R β d₀ J)
    (fun _ _ => Iff.rfl)
  rw [← hLLdef] at hB
  -- the first message
  have hden : (k : ℝ) * c * P.u ≠ 0 := mul_ne_zero (mul_ne_zero hk0.ne' hcpos.ne') hu0.ne'
  have hM1 : Real.log (((reps (Zset P S C) (k * c) P.u).image Rep.val).card : ℝ) =
      Pk * ((c : ℝ) * ((k : ℝ) * P.u)) := by
    rw [hPkdef]
    unfold Hk Ysums
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hden]
    ring
  rw [hM1] at hB
  -- the algebra
  have hn0 : (0 : ℝ) ≤ ((2 * (k * P.u + ⌊d₀⌋₊) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : ((2 * (k * P.u + ⌊d₀⌋₊) : ℕ) : ℝ) ≤ 4 * ((k : ℝ) * P.u) := by
    push_cast
    have h1 : (⌊d₀⌋₊ : ℝ) ≤ d₀ := Nat.floor_le hd0
    have h2 := Alg.d0_le_w hEnv hd₀def
    linarith
  have t2 := Alg.T2 hEnv hya
  have t3 := Alg.T3 hEnv hya
  have t4 := Alg.T4 hEnv hya hβ'
  have t5 := Alg.T5 hEnv hya hβ'
  have t6 := Alg.T6 hEnv hya hRdef hc1nn
  have t7 := Alg.T7 (lam := Real.log a) (δ := Real.exp (-(a / 8))) (s := s)
    (n := ((2 * (k * P.u + ⌊d₀⌋₊) : ℕ) : ℝ)) hEnv hya rfl rfl hn0 hn
  have t8 := Alg.T8 hEnv hya hRdef hc1nn hd₀def
  have hsum : (c : ℝ) * LL ≤
      (c : ℝ) * ((k : ℝ) * P.u) * (Pk + (374 + 4 * c1) * y + Real.log a * s) := by
    linarith [hB, t2, t3, t4, t5, t6, t7, t8]
  have hcw : 0 < (c : ℝ) * ((k : ℝ) * P.u) := mul_pos hcpos hw0
  have hinv : ((k : ℝ) * P.u) * ((k : ℝ) * P.u)⁻¹ = 1 := mul_inv_cancel₀ hwne
  have e : (c : ℝ) * ((k : ℝ) * P.u) * (LL / ((k : ℝ) * P.u)) = (c : ℝ) * LL := by
    calc (c : ℝ) * ((k : ℝ) * P.u) * (LL / ((k : ℝ) * P.u))
        = ((c : ℝ) * LL) * (((k : ℝ) * P.u) * ((k : ℝ) * P.u)⁻¹) := by
          rw [div_eq_mul_inv]; ring
      _ = (c : ℝ) * LL := by rw [hinv, mul_one]
  have hL : LL / ((k : ℝ) * P.u) ≤ Pk + (374 + 4 * c1) * y + Real.log a * s :=
    le_of_mul_le_mul_left (by rw [e]; exact hsum) hcw
  have hfinal := hfin a y x Pk (LL / ((k : ℝ) * P.u)) (Real.log a) s ha hya hx hPk0 hL0 rfl
    hsdef hL
  rw [← hx, ← hPkdef, hrate]
  exact hfinal

/-- The proved statement has the type of the pinned `entropy_experiment`. -/
theorem entropy_experiment_agrees : @entropy_experiment = @entropy_experiment_proved := rfl

end LocalCount.Level
