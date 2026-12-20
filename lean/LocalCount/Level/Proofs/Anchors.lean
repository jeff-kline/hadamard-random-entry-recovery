import LocalCount.Level.Proofs.Rank

/-!
# Lemma 2.10 (anchors under a fixed law): proof

Fix `J`.  The potential
`Q_J(S) = (10 / log m) Φ_R(W_S ∩ E_J) − dim U_R(W_S ∩ E_J) / ⌊m^{1/10}⌋`
never decreases when a row is added, and increases by at least `1` when the added row is not
`R`-cheap on `W_S ∩ E_J`.  Averaging the increase over `J ∼ μ` along the round gives the bound.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Proofs

variable (L : LatticeFacts)

lemma mem_WS {m t : ℕ} {a : Fin t → IVec m} {S : Finset (Fin t)} {v : Vec m} :
    v ∈ WS a S ↔ ∀ j ∈ S, v ∈ perp (a j) := by
  simp [WS, Submodule.mem_iInf]

lemma WS_insert_inf {m t : ℕ} (a : Fin t → IVec m) (S : Finset (Fin t)) (i : Fin t)
    (J : Finset (Fin m)) :
    WS a (insert i S) ⊓ E J = (WS a S ⊓ E J) ⊓ perp (a i) := by
  ext v
  simp only [Submodule.mem_inf, mem_WS, Finset.mem_insert, forall_eq_or_imp]
  tauto

/-- `Φ` is monotone (reversed) under inclusion. -/
lemma Phi_mono {m : ℕ} {R : ℝ} (hR : 1 ≤ R) {W' W : Sub m} (h : W' ≤ W) :
    L.Phi R W ≤ L.Phi R W' := by
  have h1 := L.Phi_le R hR W (L.U R W') ((L.U_le R hR W').trans h)
  rw [L.pot_U R hR W'] at h1
  exact h1

lemma Phi_nonpos {m : ℕ} {R : ℝ} (hR : 1 ≤ R) (W : Sub m) : L.Phi R W ≤ 0 := by
  have h1 := L.Phi_le R hR W (⊥ : Sub m) bot_le
  have hdb : dim (⊥ : Sub m) = 0 := by simp [dim]
  unfold pot at h1
  rw [L.ldet_bot, hdb] at h1
  simpa using h1

lemma Phi_lower {m : ℕ} {R : ℝ} (hR : 1 ≤ R) {W : Sub m} {J : Finset (Fin m)} (hW : W ≤ E J) :
    -((J.card : ℝ) * Real.log R) ≤ L.Phi R W := by
  have h1 := L.pot_U R hR W
  unfold pot at h1
  have h2 := L.ldet_nonneg (L.U R W)
  have h3 : dim (L.U R W) ≤ J.card := dim_le_card_of_le_E ((L.U_le R hR W).trans hW)
  have h3' : (dim (L.U R W) : ℝ) ≤ J.card := by exact_mod_cast h3
  have hℓ : 0 ≤ Real.log R := Real.log_nonneg hR
  nlinarith [mul_nonneg (sub_nonneg.mpr h3') hℓ]

lemma dimU_mono {m : ℕ} {R : ℝ} (hR : 1 ≤ R) {W' W : Sub m} (h : W' ≤ W) :
    dim (L.U R W') ≤ dim (L.U R W) :=
  dim_mono (L.U_mono R hR W' W h)

/-- The potential for a fixed `J`. -/
def Q {m t : ℕ} (a : Fin t → IVec m) (R : ℝ) (J : Finset (Fin m)) (S : Finset (Fin t)) : ℝ :=
  (10 / Real.log m) * L.Phi R (WS a S ⊓ E J) -
    (dim (L.U R (WS a S ⊓ E J)) : ℝ) / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)

lemma floor_pos {m : ℕ} (hm : 2 ≤ m) : (1 : ℝ) ≤ (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h2 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow h1 (by norm_num)
  have h3 : 1 ≤ ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ := Nat.le_floor (by simpa using h2)
  exact_mod_cast h3

lemma step_arith (lm F : ℝ) (hlm : 0 < lm) (hF : 1 ≤ F) (P P' D D' : ℝ) (hP : P ≤ P')
    (hD : D' ≤ D) (hc : ¬ (P' - P < lm / 10 ∧ D - D' < F)) :
    1 ≤ 10 / lm * (P' - P) + (D - D') / F := by
  have h10 : 0 ≤ 10 / lm := div_nonneg (by norm_num) hlm.le
  have t1 : 0 ≤ 10 / lm * (P' - P) := mul_nonneg h10 (by linarith)
  have t2 : 0 ≤ (D - D') / F := div_nonneg (by linarith) (by linarith)
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · push_neg at hc
    have : 1 ≤ 10 / lm * (P' - P) := by
      have hne := hlm.ne'
      have e : 10 / lm * (lm / 10) = 1 := by field_simp
      calc (1 : ℝ) = 10 / lm * (lm / 10) := e.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hc h10
    linarith
  · push_neg at hc
    have : 1 ≤ (D - D') / F := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith

lemma step_arith_nonneg (lm F : ℝ) (hlm : 0 < lm) (hF : 1 ≤ F) (P P' D D' : ℝ) (hP : P ≤ P')
    (hD : D' ≤ D) : 0 ≤ 10 / lm * (P' - P) + (D - D') / F := by
  have h10 : 0 ≤ 10 / lm := div_nonneg (by norm_num) hlm.le
  have t1 : 0 ≤ 10 / lm * (P' - P) := mul_nonneg h10 (by linarith)
  have t2 : 0 ≤ (D - D') / F := div_nonneg (by linarith) (by linarith)
  linarith

lemma Q_step {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR : 1 ≤ R)
    (J : Finset (Fin m)) (S : Finset (Fin t)) (i : Fin t) :
    (if Cheap L R (WS a S ⊓ E J) (a i) then (0 : ℝ) else 1) ≤
      Q L a R J (insert i S) - Q L a R J S := by
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hF := floor_pos hm
  have hW' : WS a (insert i S) ⊓ E J = (WS a S ⊓ E J) ⊓ perp (a i) := WS_insert_inf a S i J
  have hle : (WS a S ⊓ E J) ⊓ perp (a i) ≤ WS a S ⊓ E J := inf_le_left
  have hP := Phi_mono L hR hle
  have hD := dimU_mono L hR hle
  have hD' : (dim (L.U R ((WS a S ⊓ E J) ⊓ perp (a i))) : ℝ) ≤ dim (L.U R (WS a S ⊓ E J)) := by
    exact_mod_cast hD
  have hQ : Q L a R J (insert i S) - Q L a R J S =
      (10 / Real.log m) * (L.Phi R ((WS a S ⊓ E J) ⊓ perp (a i)) - L.Phi R (WS a S ⊓ E J)) +
        ((dim (L.U R (WS a S ⊓ E J)) : ℝ) -
          dim (L.U R ((WS a S ⊓ E J) ⊓ perp (a i)))) /
          (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
    unfold Q
    rw [hW']
    ring
  rw [hQ]
  by_cases hc : Cheap L R (WS a S ⊓ E J) (a i)
  · rw [if_pos hc]
    exact step_arith_nonneg _ _ hlm hF _ _ _ _ hP hD'
  · rw [if_neg hc]
    exact step_arith _ _ hlm hF _ _ _ _ hP hD' hc

lemma Q_le_zero {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR : 1 ≤ R)
    (J : Finset (Fin m)) (S : Finset (Fin t)) : Q L a R J S ≤ 0 := by
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hF := floor_pos hm
  unfold Q
  have h1 := Phi_nonpos L hR (WS a S ⊓ E J)
  have h2 : 0 ≤ (dim (L.U R (WS a S ⊓ E J)) : ℝ) /
      (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have h3 : (10 / Real.log (m : ℝ)) * L.Phi R (WS a S ⊓ E J) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by norm_num) hlm.le) h1
  linarith

lemma Q_ge {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR : 1 ≤ R)
    (J : Finset (Fin m)) (S : Finset (Fin t)) :
    -((J.card : ℝ) * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))) ≤
      Q L a R J S := by
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hF := floor_pos hm
  unfold Q
  have h1 := Phi_lower L hR (W := WS a S ⊓ E J) (J := J) inf_le_right
  have h3 : dim (L.U R (WS a S ⊓ E J)) ≤ J.card :=
    dim_le_card_of_le_E ((L.U_le R hR _).trans inf_le_right)
  have h3' : (dim (L.U R (WS a S ⊓ E J)) : ℝ) ≤ J.card := by exact_mod_cast h3
  have h4 : (10 / Real.log (m : ℝ)) * (-((J.card : ℝ) * Real.log R)) ≤
      (10 / Real.log (m : ℝ)) * L.Phi R (WS a S ⊓ E J) :=
    mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num) hlm.le)
  have h5 : (dim (L.U R (WS a S ⊓ E J)) : ℝ) / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ≤
      (J.card : ℝ) / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) :=
    div_le_div_of_nonneg_right h3' (by linarith)
  have e1 : (J.card : ℝ) * (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ))
      = (10 / Real.log (m : ℝ)) * ((J.card : ℝ) * Real.log R) +
        (J.card : ℝ) / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := by
    ring
  rw [e1]
  linarith

theorem anchors_aux {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR2 : 2 ≤ R)
    (μ : Law m) {ε : ℝ} (hε0 : 0 < ε) (S₀ : Finset (Fin t)) :
    ((round L a R μ ε S₀ \ S₀).card : ℝ) ≤
      ε⁻¹ * μ.meanCard *
        (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) := by
  have hR : 1 ≤ R := by linarith
  have hF := floor_pos hm
  have hlm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  have hlR : 0 ≤ Real.log R := Real.log_nonneg hR
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 10 * Real.log R / Real.log m +
      1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) := ⟨_, rfl⟩
  rw [← hB]
  -- the claim, by induction on the number of steps
  have claim : ∀ n : ℕ,
      ε * (((roundStep L a R μ ε)^[n] S₀ \ S₀).card : ℝ) ≤
        ∑ J, μ.w J * (Q L a R J ((roundStep L a R μ ε)^[n] S₀) - Q L a R J S₀) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      generalize (roundStep L a R μ ε)^[n] S₀ = S at ih ⊢
      by_cases hb : (roundBad L a R μ ε S).Nonempty
      · have hstep : roundStep L a R μ ε S = insert ((roundBad L a R μ ε S).min' hb) S := by
          unfold roundStep
          rw [dif_pos hb]
        rw [hstep]
        have himem := Finset.min'_mem (roundBad L a R μ ε S) hb
        generalize (roundBad L a R μ ε S).min' hb = i at himem ⊢
        have hprob : ε < μ.prob fun J => ¬ Cheap L R (WS a S ⊓ E J) (a i) := by
          unfold roundBad at himem
          exact (Finset.mem_filter.mp himem).2.2
        have hcard : ((insert i S \ S₀).card : ℝ) ≤ ((S \ S₀).card : ℝ) + 1 := by
          have hsub : insert i S \ S₀ ⊆ insert i (S \ S₀) := by
            intro x hx
            simp only [Finset.mem_sdiff, Finset.mem_insert] at hx ⊢
            tauto
          have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
          exact_mod_cast this
        have hsum : ε < ∑ J, μ.w J * (Q L a R J (insert i S) - Q L a R J S) := by
          refine lt_of_lt_of_le hprob ?_
          unfold Law.prob
          apply Finset.sum_le_sum
          intro J _
          have hq := Q_step L hm a hR J S i
          have hw := μ.nonneg J
          by_cases hc : Cheap L R (WS a S ⊓ E J) (a i)
          · rw [if_pos hc] at hq
            rw [if_neg (not_not_intro hc)]
            exact mul_nonneg hw hq
          · rw [if_neg hc] at hq
            rw [if_pos hc]
            have := mul_le_mul_of_nonneg_left hq hw
            linarith
        have hsplit : ∑ J, μ.w J * (Q L a R J (insert i S) - Q L a R J S₀) =
            ∑ J, μ.w J * (Q L a R J (insert i S) - Q L a R J S) +
              ∑ J, μ.w J * (Q L a R J S - Q L a R J S₀) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro J _
          ring
        rw [hsplit]
        have := mul_le_mul_of_nonneg_left hcard hε0.le
        linarith
      · have hstep : roundStep L a R μ ε S = S := by
          unfold roundStep
          rw [dif_neg hb]
        rw [hstep]
        exact ih
  -- the final estimate
  have hfin := claim t
  have hround : (roundStep L a R μ ε)^[t] S₀ = round L a R μ ε S₀ := rfl
  rw [hround] at hfin
  have hbd : ∑ J, μ.w J * (Q L a R J (round L a R μ ε S₀) - Q L a R J S₀) ≤
      μ.meanCard * B := by
    unfold Law.meanCard
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro J _
    have h1 := Q_le_zero L hm a hR J (round L a R μ ε S₀)
    have h2 := Q_ge L hm a hR J S₀
    have hw := μ.nonneg J
    have : Q L a R J (round L a R μ ε S₀) - Q L a R J S₀ ≤ (J.card : ℝ) * B := by
      rw [hB]; linarith
    calc μ.w J * (Q L a R J (round L a R μ ε S₀) - Q L a R J S₀) ≤ μ.w J * ((J.card : ℝ) * B) :=
          mul_le_mul_of_nonneg_left this hw
      _ = μ.w J * (J.card : ℝ) * B := by ring
  have h := hfin.trans hbd
  have hεinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0.le
  calc ((round L a R μ ε S₀ \ S₀).card : ℝ)
      = ε⁻¹ * (ε * ((round L a R μ ε S₀ \ S₀).card : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hε0.ne', one_mul]
    _ ≤ ε⁻¹ * (μ.meanCard * B) := mul_le_mul_of_nonneg_left h hεinv
    _ = ε⁻¹ * μ.meanCard * B := by ring

end Proofs
end LocalCount.Level
