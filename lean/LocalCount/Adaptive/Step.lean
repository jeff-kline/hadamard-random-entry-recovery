import LocalCount.Defs
import LocalCount.Adaptive.State2

/-!
# One layer step of the full strategy (M3b, stage 2)

`step_b`: steps (a) and (b) of a layer `j < j*` preserve `Inv2` (Lemma 7.2(ii) is proved here, via
the witness walk `extend` and `bound_W`).  `step_sat`: step (a) of the saturated layer `j*`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma ext_phase_cc (S : Setting ι) {i : ℕ} {σ : St2 ι}
    (h : σ.cc ≤ 2 * S.lam * ((Fintype.card ι : ℝ) - S.rho i)) :
    σ.cc ≤ 2 * S.lam * ((Fintype.card ι : ℝ) - S.rho (i + 1)) := by
  have h1 := rho_nonneg S i
  have h2 := mul_nonneg S.lam_pos.le h1
  rw [rho_succ]
  nlinarith

lemma Ext.next {S : Setting ι} {i : ℕ} {c c' : ℕ → ℕ} {σ : St2 ι} (h : Ext S i c σ)
    (hc : ∀ m ≤ S.jstar, c m = c' m) : Ext S (i + 1) c' σ where
  cntBl := (h.congr_c hc).cntBl
  PkQ := (h.congr_c hc).PkQ
  Aemp := (h.congr_c hc).Aemp
  size := h.size
  ccb := ext_phase_cc S h.ccb
  lay := (h.congr_c hc).lay

lemma r0_facts (S : Setting ι) {i j : ℕ} (hji : j ≤ i) (hj : j < S.jstar) {σ : St2 ι}
    (hI : Inv2 S i j σ) :
    R0 i j σ ⊆ S.X ∧ (∀ y ∈ R0 i j σ, ∀ y' ∈ R0 i j σ, (hammingDist y y' : ℝ) ≤ S.rho j) ∧
    σ.V ⊆ R0 i j σ ∧
    ((cntf i j j = 0 ∧ σ.A (j + 1) = ∅) ∨
     (1 ≤ cntf i j j ∧ ∃ (s0 : ℕ) (x0 : Fin (s0 + 1) → CW S) (τ0 : Fin s0 → Fin (S.H - j)),
        Core S (Rc S (R0 i j σ)) (σ.Pk j) (cntf i j j) x0 τ0 ∧
        s0 ≤ 2 * (σ.A (j + 1)).card + (cntf i j j - 1) ∧
        stepSum (aS S) x0 ≤ ∑ u ∈ range (cntf i j j - 1), S.rho (j + u)
          + 2 * ((σ.A (j + 1)).card : ℝ) / S.eps j ∧
        σ.A (j + 1) ⊆ Cov S (σ.Bk j) x0 τ0 ∧
        ∀ y ∈ σ.V, (∀ t < cntf i j j, ∀ c ∈ σ.Pk j t, (x0 (Fin.last s0)).1 c = y c) ∧
          (hammingDist (x0 (Fin.last s0)).1 y : ℝ) ≤ S.rho (j + cntf i j j - 1))) := by
  rcases Nat.eq_or_lt_of_le hji with h | h
  · subst h
    have e : R0 j j σ = σ.V := by unfold R0; rw [if_pos rfl]
    rw [e]
    refine ⟨hI.1.VX, hI.1.diam, subset_rfl, Or.inl ⟨?_, ?_⟩⟩
    · rw [cntf_self]; omega
    · apply hI.2.Aemp j hj
      rw [cntf_self]; omega
  · have e : R0 i j σ = σ.Rt j := by unfold R0; rw [if_neg (Nat.ne_of_lt h)]
    have h1 : 1 ≤ cntf i j j := by rw [cntf_self]; omega
    obtain ⟨hRX, hRne, hRd, hVR, hpot, hw⟩ := hI.2.lay j hj h1
    rw [e]
    exact ⟨hRX, hRd, hVR, Or.inr ⟨h1, hw⟩⟩

lemma pot_old (S : Setting ι) {i j : ℕ} (hji : j ≤ i) (hiH : i < S.H) (hj : j < S.jstar)
    {σ : St2 ι} (hI : Inv2 S i j σ) (hV : σ.V.Nonempty) :
    ∑ ω ∈ valid S (Rc S (R0 i j σ)) (S.H - j) (Lmax S),
      wgt S (S.q j) (Rc S (R0 i j σ)) (S.H - j) (σ.Pk j) (σ.Bk j) (cntf i j j) ω ≤ 1 / 2 := by
  rcases Nat.eq_or_lt_of_le hji with h | h
  · subst h
    have e : R0 j j σ = σ.V := by unfold R0; rw [if_pos rfl]
    rw [e]
    have hne : (Rc S σ.V).Nonempty := by
      obtain ⟨v, hv⟩ := hV
      exact ⟨⟨v, hI.1.VX hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have h0 : ∀ ω : LW S (S.H - j), wgt S (S.q j) (Rc S σ.V) (S.H - j) (σ.Pk j) (σ.Bk j)
        (cntf j j j) ω = w0 S (Rc S σ.V) (S.H - j) ω := by
      intro ω
      rw [cntf_self, Nat.sub_self]
      unfold wgt
      simp
    rw [Finset.sum_congr rfl (fun ω _ => h0 ω)]
    exact w0_sum S (Rc S σ.V) hne (by omega) (Lmax S)
  · have e : R0 i j σ = σ.Rt j := by unfold R0; rw [if_neg (Nat.ne_of_lt h)]
    have h1 : 1 ≤ cntf i j j := by rw [cntf_self]; omega
    obtain ⟨_, _, _, _, hpot, _⟩ := hI.2.lay j hj h1
    rw [e]
    exact hpot

lemma afterA2_cntBl {S : Setting ι} {i j : ℕ} {σ : St2 ι} (hI : Inv2 S i j σ) (hji : j ≤ i)
    (hjs : j ≤ S.jstar) (P : Finset ι) (a : P → Bool) :
    ∀ m ≤ S.jstar, (afterA2 i j σ P a).Bl m =
      (range (cntf i (j + 1) m)).biUnion ((afterA2 i j σ P a).Bk m) := by
  intro m hm
  by_cases hmj : m = j
  · subst hmj
    rw [afterA2_Bl, if_pos rfl, afterA2_Bk_self, cntf_succ_self hji, Finset.range_succ,
      Finset.biUnion_insert]
    have h1 : (range (cntf i m m)).biUnion
        (Function.update (σ.Bk m) (cntf i m m) (σ.A m \ σ.Bl m))
        = (range (cntf i m m)).biUnion (σ.Bk m) := by
      apply Finset.biUnion_congr rfl
      intro t ht
      exact Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp ht)) _ _
    rw [h1, Function.update_self, ← hI.2.cntBl m hjs]
    exact (Finset.sdiff_union_of_subset (hI.1.blA m)).symm
  · rw [afterA2_Bl, if_neg hmj, afterA2_Bk_ne hmj, cntf_succ_ne hmj]
    exact hI.2.cntBl m hm

lemma afterA2_PkQ {S : Setting ι} {i j : ℕ} {σ : St2 ι} (hI : Inv2 S i j σ) (hji : j ≤ i)
    (hjs : j ≤ S.jstar) (P : Finset ι) (a : P → Bool) :
    ∀ m ≤ S.jstar, ∀ t < cntf i (j + 1) m,
      (afterA2 i j σ P a).Pk m t ⊆ (afterA2 i j σ P a).Qd := by
  intro m hm t ht
  rw [afterA2_Qd]
  by_cases hmj : m = j
  · subst hmj
    rw [cntf_succ_self hji] at ht
    rw [afterA2_Pk_self]
    by_cases hte : t = cntf i m m
    · rw [hte, Function.update_self]
      exact Finset.subset_union_right
    · rw [Function.update_of_ne hte]
      exact (hI.2.PkQ m hjs t (by omega)).trans Finset.subset_union_left
  · rw [cntf_succ_ne hmj] at ht
    rw [afterA2_Pk_ne hmj]
    exact (hI.2.PkQ m hm t ht).trans Finset.subset_union_left

theorem step_b (S : Setting ι) (hS : Aux S) {i j : ℕ} (hji : j ≤ i) (hiH : i < S.H)
    (hj : j < S.jstar) {σ : St2 ι} (hI : Inv2 S i j σ) {P : Finset ι}
    (hPB : P ⊆ σ.A j \ σ.Bl j) (a : P → Bool)
    (hVa : (afterA2 i j σ P a).V.Nonempty)
    (hpot : ∑ ω ∈ valid S (Rc S (R0 i j σ)) (S.H - j) (Lmax S),
        wgt S (S.q j) (Rc S (R0 i j σ)) (S.H - j) (Function.update (σ.Pk j) (cntf i j j) P)
          (Function.update (σ.Bk j) (cntf i j j) (σ.A j \ σ.Bl j)) (cntf i j j + 1) ω ≤ 1 / 2) :
    ∃ A' : Finset ι, Inv2 S i (j + 1) (afterB2 j (afterA2 i j σ P a) A') := by
  obtain ⟨hF1, hF2, hF3, hF4⟩ := r0_facts S hji hj hI
  have hjH : j < S.H := by omega
  have hI1 : Inv S i j (afterA2 i j σ P a).toSt :=
    (afterA_inv hI.1 a hPB (fun h => absurd h (Nat.ne_of_lt hj))).1
  have hVsub : (afterA2 i j σ P a).V ⊆ σ.V := Finset.filter_subset _ _
  obtain ⟨xn, hxnV⟩ : ∃ xn : CW S, xn.1 ∈ (afterA2 i j σ P a).V := by
    obtain ⟨xv, hxv⟩ := hVa
    exact ⟨⟨xv, hI1.VX hxv⟩, hxv⟩
  have hxnR : xn ∈ Rc S (R0 i j σ) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF3 (hVsub hxnV)⟩
  have hPkQ := afterA2_PkQ hI hji hj.le P a
  have hVag : ∀ y ∈ (afterA2 i j σ P a).V, ∀ t < cntf i j j + 1,
      ∀ c ∈ (afterA2 i j σ P a).Pk j t, xn.1 c = y c := by
    intro y hy t ht c hc
    have ht' : t < cntf i (j + 1) j := by rw [cntf_succ_self hji]; exact ht
    exact hI1.agree xn.1 hxnV y hy c (hPkQ j hj.le t ht' hc)
  have hρe : j + cntf i j j = i := by rw [cntf_self]; omega
  have hdiam : ∀ y ∈ (afterA2 i j σ P a).V, (hammingDist xn.1 y : ℝ) ≤ S.rho i :=
    fun y hy => hI1.diam xn.1 hxnV y hy
  have hθ : 0 ≤ S.eps j * S.rho i := mul_nonneg (S.eps_nonneg j) (rho_nonneg S i)
  obtain ⟨A', Y, hA1, hA2, hYV, hA3, hY1, hY2, hY3, hY4⟩ :=
    loop_exists' ((afterA2 i j σ P a).A j) (afterA2 i j σ P a).V xn.1 hθ _
      ((afterA2 i j σ P a).A (j + 1)) (hI1.nest j) le_rfl
  have hYne : ∀ y ∈ Y, y ≠ xn.1 := by
    intro y hy hyx
    have h1 := hY1 y hy
    rw [hyx, Dset_self] at h1
    simp only [Finset.empty_inter, Finset.card_empty, Nat.cast_zero] at h1
    linarith
  have hYX : ∀ y ∈ Y, y ∈ S.X := fun y hy => hI1.VX (hYV hy)
  have hAB : A' ⊆ (range (cntf i j j + 1)).biUnion ((afterA2 i j σ P a).Bk j) := by
    intro c hc
    have h1 : c ∈ (afterA2 i j σ P a).Bl j := by
      rw [afterA2_Bl, if_pos rfl]
      exact hA2 hc
    have h2 := afterA2_cntBl hI hji hj.le P a j hj.le
    rw [h2, cntf_succ_self hji] at h1
    exact h1
  have hold : (cntf i j j = 0 ∧ σ.A (j + 1) = ∅) ∨
      (1 ≤ cntf i j j ∧ ∃ (s0 : ℕ) (x0 : Fin (s0 + 1) → CW S) (τ0 : Fin s0 → Fin (S.H - j)),
        Core S (Rc S (R0 i j σ)) ((afterA2 i j σ P a).Pk j) (cntf i j j) x0 τ0 ∧
        s0 ≤ 2 * (σ.A (j + 1)).card + (cntf i j j - 1) ∧
        stepSum (aS S) x0 ≤ ∑ u ∈ range (cntf i j j - 1), S.rho (j + u)
          + 2 * ((σ.A (j + 1)).card : ℝ) / S.eps j ∧
        σ.A (j + 1) ⊆ Cov S ((afterA2 i j σ P a).Bk j) x0 τ0 ∧
        ∀ y ∈ (afterA2 i j σ P a).V,
          (∀ t < cntf i j j, ∀ c ∈ (afterA2 i j σ P a).Pk j t, (x0 (Fin.last s0)).1 c = y c) ∧
          (hammingDist (x0 (Fin.last s0)).1 y : ℝ) ≤ S.rho (j + cntf i j j - 1)) := by
    rcases hF4 with h | ⟨h1, s0, x0, τ0, hC, hs, hst, hcov, hpiv⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, s0, x0, τ0, ?_, hs, hst, ?_, ?_⟩
      · refine core_congr_Pk ?_ hC
        intro t ht
        rw [afterA2_Pk_self, Function.update_of_ne (Nat.ne_of_lt ht)]
      · refine hcov.trans (cov_congr_Bk hC.2.2.1 ?_)
        intro t ht
        rw [afterA2_Bk_self, Function.update_of_ne (Nat.ne_of_lt ht)]
      · intro y hy
        obtain ⟨hp1, hp2⟩ := hpiv y (hVsub hy)
        refine ⟨fun t ht c hc => hp1 t ht c ?_, hp2⟩
        rwa [afterA2_Pk_self, Function.update_of_ne (Nat.ne_of_lt ht)] at hc
  obtain ⟨s, x, τ, hC, hs, hst, hcov, hlast⟩ := extend S (R := Rc S (R0 i j σ))
    (Pk := (afterA2 i j σ P a).Pk j) (Bk := (afterA2 i j σ P a).Bk j) (n0 := cntf i j j)
    (T := S.H - j) (m := j) (by rw [cntf_self]; omega) xn hxnR (afterA2 i j σ P a).V hxnV
    (σ.A (j + 1)) A' (S.rho i) (S.eps j) (hS.eps_pos j) (by rw [hρe]) Y hYV hVag hdiam hold
    hYne hYX hY2 hY3 hA1 hY4 hAB
  have hsL : s ≤ Lmax S := by
    have h1 : A'.card ≤ Fintype.card ι := Finset.card_le_univ A'
    unfold Lmax
    rw [cntf_self] at hs
    omega
  have hsumA : ∑ ω ∈ valid S (Rc S (R0 i j σ)) (S.H - j) (Lmax S),
      wgt S (S.q j) (Rc S (R0 i j σ)) (S.H - j) ((afterA2 i j σ P a).Pk j)
        ((afterA2 i j σ P a).Bk j) (cntf i j j + 1) ω ≤ 1 / 2 := by
    rw [afterA2_Pk_self, afterA2_Bk_self]
    exact hpot
  have hRne : (Rc S (R0 i j σ)).Nonempty := ⟨xn, hxnR⟩
  have hcardR : ((Rc S (R0 i j σ)).card : ℝ) ≤ Real.exp (S.lam * S.rho j) := by
    have h1 : (Rc S (R0 i j σ)).card ≤ (R0 i j σ).card := by
      calc (Rc S (R0 i j σ)).card = ((Rc S (R0 i j σ)).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (R0 i j σ).card := by
            apply Finset.card_le_card
            intro y hy
            obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hy
            exact (Finset.mem_filter.mp hx').2
    have h2 := ball_card S hF1 (rho_nonneg S j) hF2
    exact le_trans (by exact_mod_cast h1) h2
  have hstep : stepSum (aS S) x ≤ 2 * S.rho j + 2 * (A'.card : ℝ) / S.eps j := by
    have := geom_le S j (cntf i j j)
    linarith
  have hsize := bound_W S (q := S.q j) (rho := S.rho j) (eps := S.eps j)
    (R := Rc S (R0 i j σ)) (Pk := (afterA2 i j σ P a).Pk j) (Bk := (afterA2 i j σ P a).Bk j)
    (n := cntf i j j + 1) (T := S.H - j) (L := Lmax S) (s := s) (x := x) (τ := τ) (A1 := A')
    S.lam_pos (hS.eps_pos j) (rho_nonneg S j) (hS.q_lt j hj) hRne hC hsL hcov hsumA hstep
    (tlog S hS hjH) hcardR
  have hLayJ : Lay S j (cntf i j j + 1) (R0 i j σ) ((afterA2 i j σ P a).Pk j)
      ((afterA2 i j σ P a).Bk j) A' (afterA2 i j σ P a).V := by
    have hRne' : (R0 i j σ).Nonempty := ⟨xn.1, hF3 (hVsub hxnV)⟩
    have e1 : cntf i j j + 1 - 1 = cntf i j j := Nat.add_sub_cancel
    refine ⟨hF1, hRne', hF2, hVsub.trans hF3, hsumA, s, x, τ, hC, ?_, ?_, hcov, ?_⟩
    · rw [e1]; exact hs
    · rw [e1]; exact hst
    · intro y hy
      refine ⟨?_, ?_⟩
      · rw [hlast]; exact hVag y hy
      · rw [hlast]
        have e : j + (cntf i j j + 1) - 1 = i := by rw [cntf_self]; omega
        rw [e]
        exact hdiam y hy
  refine ⟨A', ?_, ?_⟩
  · have hb : ∀ y ∈ (afterA2 i j σ P a).V, ∀ y' ∈ (afterA2 i j σ P a).V,
        ((Dset y y' ∩ ((afterA2 i j σ P a).A j \ A')).card : ℝ) ≤ 2 * S.eps j * S.rho i := by
      intro y hy y' hy'
      have := pair_bound ((afterA2 i j σ P a).A j \ A') (hA3 y hy) (hA3 y' hy')
      calc _ ≤ 2 * (S.eps j * S.rho i) := this
        _ = _ := by ring
    exact afterB_inv hI1 hj hA1 hA2 hb
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm
      exact afterA2_cntBl hI hji hj.le P a m hm
    · intro m hm t ht
      exact hPkQ m hm t ht
    · intro m hm h0
      by_cases hmj : m = j
      · subst hmj
        rw [cntf_succ_self hji] at h0
        omega
      · rw [cntf_succ_ne hmj] at h0
        have := hI.2.Aemp m hm h0
        rw [afterB2_A, if_neg (by omega)]
        exact this
    · intro m hm
      by_cases hmj : m = j
      · subst hmj
        rw [afterB2_A, if_pos rfl]
        exact hsize
      · rw [afterB2_A, if_neg (by omega)]
        exact hI.2.size m hm
    · exact hI.2.ccb
    · intro m hm h1
      by_cases hmj : m = j
      · rw [hmj, cntf_succ_self hji, afterB2_Rt, afterA2_Rt_self, afterB2_Pk, afterB2_Bk,
          afterB2_A, if_pos rfl, afterB2_V]
        exact hLayJ
      · have h1' : 1 ≤ cntf i j m := by rw [← cntf_succ_ne hmj]; exact h1
        have hl := (hI.2.lay m hm h1').mono_V hVsub
        rw [cntf_succ_ne hmj, afterB2_Rt, afterA2_Rt,
          if_neg (show ¬ (j = i ∧ m = j) from fun h => hmj h.2), afterB2_Pk, afterB2_Bk,
          afterA2_Pk_ne hmj, afterA2_Bk_ne hmj, afterB2_A,
          if_neg (show ¬ (m + 1 = j + 1) by omega), afterA2_A, afterB2_V]
        exact hl

theorem step_sat (S : Setting ι) {i : ℕ} (hjs : S.jstar ≤ i) {σ : St2 ι}
    (hI : Inv2 S i S.jstar σ) {P : Finset ι} (hPB : P ⊆ σ.A S.jstar \ σ.Bl S.jstar)
    (hsat : σ.A S.jstar \ σ.Bl S.jstar ⊆ P) (a : P → Bool) :
    Inv2 S (i + 1) 0 (afterA2 i S.jstar σ P a) := by
  obtain ⟨hI1, hBl1, hQ⟩ := afterA_inv hI.1 a hPB (fun _ => hsat)
  have hbase : Inv S (i + 1) 0 (afterA2 i S.jstar σ P a).toSt :=
    inv_next hI1 (sat_diam hI1 rfl (hQ rfl))
  have hext : Ext S i (cntf i (S.jstar + 1)) (afterA2 i S.jstar σ P a) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact afterA2_cntBl hI hjs le_rfl P a
    · exact afterA2_PkQ hI hjs le_rfl P a
    · intro m hm h0
      have hmj : m ≠ S.jstar := Nat.ne_of_lt hm
      rw [cntf_succ_ne hmj] at h0
      exact hI.2.Aemp m hm h0
    · intro m hm
      exact hI.2.size m hm
    · exact hI.2.ccb
    · intro m hm h1
      have hmj : m ≠ S.jstar := Nat.ne_of_lt hm
      have h1' : 1 ≤ cntf i S.jstar m := by rw [← cntf_succ_ne hmj]; exact h1
      have hl := (hI.2.lay m hm h1').mono_V (Finset.filter_subset _ _ :
        (afterA2 i S.jstar σ P a).V ⊆ σ.V)
      rw [cntf_succ_ne hmj, afterA2_Rt, if_neg (show ¬ (S.jstar = i ∧ m = S.jstar) from
        fun h => hmj h.2), afterA2_Pk_ne hmj, afterA2_Bk_ne hmj, afterA2_A]
      exact hl
  exact ⟨hbase, hext.next (fun m hm => cntf_phase hm)⟩

end LocalCount.Adaptive
