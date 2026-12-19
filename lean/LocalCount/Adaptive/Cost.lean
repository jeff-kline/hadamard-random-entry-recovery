import LocalCount.Defs
import LocalCount.Adaptive.Step

/-!
# The cost budget induction (M3b, stage 2)

`layer_goal2`, `phase_goal2`: for every state satisfying `Inv2` there is a strategy identifying
every word of the version space, with at most `rb` further rounds and real cost at most
`Mt - ch σ + rb`.  `identify_cost` is the resulting bound `cost ≤ 594 λ ℓ`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem layer_goal2 (S : Setting ι) (hS : Aux S) (i : ℕ) (hi : i < S.H)
    (K : ∀ σ : St2 ι, Inv2 S (i + 1) 0 σ →
      ∃ T, SvR σ.V T (S.rb (i + 1)) (Mt S - ch S σ + (S.rb (i + 1) : ℝ))) :
    ∀ k j : ℕ, j + k = i + 1 → j ≤ S.jstar → ∀ σ : St2 ι, Inv2 S i j σ →
      ∃ T, SvR σ.V T ((k + 1) + S.rb (i + 1))
        (Mt S - ch S σ + (((k + 1) + S.rb (i + 1) : ℕ) : ℝ)) := by
  intro k
  induction k with
  | zero =>
    intro j hjk hj σ hI
    have hj' : j = i + 1 := by omega
    subst hj'
    have hρi := rho_nonneg S i
    have hr0 : (0 : ℝ) ≤ (S.rb (i + 1) : ℝ) := Nat.cast_nonneg _
    by_cases hρ : 0 < S.rho i
    · have hfar : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, S.rho i / 2 < (hammingDist y y' : ℝ) →
          S.rho i / 4 < ((Dset y y' ∩ σ.A (i + 1)).card : ℝ) := by
        intro y hy y' hy' hd
        have := diam_decomp hI.1 (i + 1) le_rfl hj hy hy'
        linarith
      obtain ⟨Q, hQc, hQm⟩ := step_c S hI.1.VX hρ hI.1.diam (σ.A (i + 1)) hfar
      have hQr : (Q.card : ℝ) ≤ S.lam * S.rho i + 1 := by
        have h1 : (Q.card : ℝ) ≤ (⌈12 * S.lam * ((σ.A (i + 1)).card : ℝ)⌉₊ : ℝ) := by
          exact_mod_cast hQc
        have h0 : (0 : ℝ) ≤ 12 * S.lam * ((σ.A (i + 1)).card : ℝ) :=
          mul_nonneg (by linarith [S.lam_pos]) (Nat.cast_nonneg _)
        have h2 := Nat.ceil_lt_add_one h0
        have h3 := hI.2.size i (by omega)
        have h4 := hS.eps_le i
        have h5 : 12 * S.lam * ((σ.A (i + 1)).card : ℝ) ≤ S.lam * S.rho i := by
          calc 12 * S.lam * ((σ.A (i + 1)).card : ℝ)
              ≤ 12 * S.lam * (S.eps i * S.rho i / 2) :=
                mul_le_mul_of_nonneg_left h3 (by linarith [S.lam_pos])
            _ = 6 * S.eps i * (S.lam * S.rho i) := by ring
            _ ≤ 1 * (S.lam * S.rho i) :=
                mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg S.lam_pos.le hρi)
            _ = S.lam * S.rho i := one_mul _
        linarith
      have hall : ∀ b : Q → Bool, ∃ T, SvR (σ.V.filter fun y => ∀ c : Q, y c.1 = b c) T
          (S.rb (i + 1)) (Mt S - ch S σ - S.lam * S.rho i + (S.rb (i + 1) : ℝ)) := by
        intro b
        have hI1 := afterC_inv hI.1 Q b
        have hbase : Inv S (i + 1) 0 (afterC2 (S.lam * S.rho i) σ Q b).toSt := by
          apply inv_next hI1
          intro y hy y' hy'
          by_contra hlt
          rw [not_le, rho_succ] at hlt
          have hy1 := Finset.mem_filter.mp hy
          have hy2 := Finset.mem_filter.mp hy'
          obtain ⟨c, hc⟩ := hQm y hy1.1 y' hy2.1 hlt
          rw [Finset.mem_inter, mem_Dset] at hc
          exact hc.2 ((hy1.2 ⟨c, hc.1⟩).trans (hy2.2 ⟨c, hc.1⟩).symm)
        have hext : Ext S (i + 1) (cntf (i + 1) 0) (afterC2 (S.lam * S.rho i) σ Q b) := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro m hm
            have := hI.2.cntBl m hm
            rw [cntf_next] at this
            exact this
          · intro m hm t ht
            have ht' : t < cntf i (i + 1) m := by rw [cntf_next]; exact ht
            exact (hI.2.PkQ m hm t ht').trans Finset.subset_union_left
          · intro m hm h0
            exact hI.2.Aemp m hm (by rw [cntf_next]; exact h0)
          · intro m hm
            exact hI.2.size m hm
          · have := hI.2.ccb
            show σ.cc + S.lam * S.rho i ≤ _
            rw [rho_succ]
            linarith
          · intro m hm h1
            have h1' : 1 ≤ cntf i (i + 1) m := by rw [cntf_next]; exact h1
            have hl := (hI.2.lay m hm h1').mono_V (Finset.filter_subset _ _ :
              (afterC2 (S.lam * S.rho i) σ Q b).V ⊆ σ.V)
            rw [cntf_next] at hl
            exact hl
        obtain ⟨T, hT⟩ := K (afterC2 (S.lam * S.rho i) σ Q b) ⟨hbase, hext⟩
        rw [ch_afterC] at hT
        exact ⟨T, hT.mono le_rfl (by linarith)⟩
      choose Ts hTs using hall
      refine ⟨Strategy.ask Q Ts, ?_⟩
      have := SvR.ask (V := σ.V) Q Ts (r := S.rb (i + 1))
        (c := Mt S - ch S σ + ((S.rb (i + 1) + 1 : ℕ) : ℝ)) hTs (by push_cast; linarith)
      exact this.mono (by omega) (by push_cast; linarith)
    · have hρ0 : S.rho i ≤ 0 := not_lt.mp hρ
      have hbase : Inv S (i + 1) 0 σ.toSt := by
        apply inv_next hI.1
        intro y hy y' hy'
        have := hI.1.diam y hy y' hy'
        rw [rho_succ]
        linarith
      have hext : Ext S (i + 1) (cntf (i + 1) 0) σ :=
        hI.2.next (fun m _ => cntf_next i m)
      obtain ⟨T, hT⟩ := K σ ⟨hbase, hext⟩
      exact ⟨T, hT.mono (by omega) (by push_cast; linarith)⟩
  | succ k ih =>
    intro j hjk hj σ hI
    have hji : j ≤ i := by omega
    by_cases hV0 : σ.V = ∅
    · exact ⟨Strategy.done (fun _ => false), SvR.of_empty hV0 _ _ _⟩
    have hVne : σ.V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV0
    by_cases hjs : j = S.jstar
    · have hq1 : S.q j = 1 := by rw [hjs]; exact S.q_sat
      obtain ⟨P, hPB, hPc, -⟩ := averaging (σ.A j \ σ.Bl j) (q := S.q j) (S.q_pos _) (S.q_le _)
        (∅ : Finset Unit) (fun _ => (0 : ℝ)) (by intro ω hω; simp at hω)
        (fun _ => (∅ : Finset ι)) (by intro ω hω; simp at hω)
      have hsat : σ.A j \ σ.Bl j ⊆ P := by
        have hq1' : S.q j = 1 := hq1
        rw [hq1'] at hPc
        have hPc' : P.card = (σ.A j \ σ.Bl j).card := by
          rw [hPc]; simp
        have := Finset.eq_of_subset_of_card_le hPB (le_of_eq hPc'.symm)
        rw [this]
      have hPr : (P.card : ℝ) ≤ S.q j * ((σ.A j \ σ.Bl j).card : ℝ) + 1 := by
        rw [hPc]
        exact (Nat.ceil_lt_add_one (mul_nonneg (S.q_pos _).le (Nat.cast_nonneg _))).le
      have hall : ∀ a : P → Bool, ∃ T, SvR (σ.V.filter fun y => ∀ c : P, y c.1 = a c) T
          (S.rb (i + 1)) (Mt S - ch S σ - S.q j * ((σ.A j \ σ.Bl j).card : ℝ)
            + (S.rb (i + 1) : ℝ)) := by
        intro a
        have hI2 := step_sat S hjs hji hI hPB hsat a
        obtain ⟨T, hT⟩ := K (afterA2 i j σ P a) hI2
        rw [ch_afterA S hj (hI.1.blA j) P a] at hT
        exact ⟨T, hT.mono le_rfl (by linarith)⟩
      choose Ts hTs using hall
      refine ⟨Strategy.ask P Ts, ?_⟩
      have := SvR.ask (V := σ.V) P Ts (r := S.rb (i + 1))
        (c := Mt S - ch S σ + ((S.rb (i + 1) + 1 : ℕ) : ℝ)) hTs (by push_cast; linarith)
      exact this.mono (by omega) (by push_cast; linarith)
    · have hjlt : j < S.jstar := lt_of_le_of_ne hj hjs
      have hpot0 := pot_old S hji hi hjlt hI hVne
      obtain ⟨Pn, hPnB, hPnc, hPns⟩ := potential_step S (S.q_pos j) (S.q_le j)
        (Rc S (R0 i j σ)) (S.H - j) (Lmax S) (σ.Pk j) (σ.Bk j) (cntf i j j) (σ.A j \ σ.Bl j)
      have hpot := le_trans hPns hpot0
      have hPr : (Pn.card : ℝ) ≤ S.q j * ((σ.A j \ σ.Bl j).card : ℝ) + 1 := by
        rw [hPnc]
        exact (Nat.ceil_lt_add_one (mul_nonneg (S.q_pos _).le (Nat.cast_nonneg _))).le
      have hall : ∀ a : Pn → Bool, ∃ T, SvR (σ.V.filter fun y => ∀ c : Pn, y c.1 = a c) T
          ((k + 1) + S.rb (i + 1)) (Mt S - ch S σ - S.q j * ((σ.A j \ σ.Bl j).card : ℝ)
            + (((k + 1) + S.rb (i + 1) : ℕ) : ℝ)) := by
        intro a
        by_cases hVa : (afterA2 i j σ Pn a).V = ∅
        · exact ⟨Strategy.done (fun _ => false), SvR.of_empty hVa _ _ _⟩
        · obtain ⟨A', hI2⟩ := step_b S hS hji hi hjlt hI hPnB a
            (Finset.nonempty_iff_ne_empty.mpr hVa) hpot
          obtain ⟨T, hT⟩ := ih (j + 1) (by omega) (by omega) _ hI2
          rw [ch_afterB, ch_afterA S hj (hI.1.blA j) Pn a] at hT
          exact ⟨T, hT.mono le_rfl (by linarith)⟩
      choose Ts hTs using hall
      refine ⟨Strategy.ask Pn Ts, ?_⟩
      have := SvR.ask (V := σ.V) Pn Ts (r := (k + 1) + S.rb (i + 1))
        (c := Mt S - ch S σ + ((((k + 1) + S.rb (i + 1)) + 1 : ℕ) : ℝ)) hTs
        (by push_cast; linarith)
      exact this.mono (by omega) (by push_cast; linarith)

theorem phase_goal2 (S : Setting ι) (hS : Aux S) :
    ∀ d i : ℕ, i + d = S.H → ∀ σ : St2 ι, Inv2 S i 0 σ →
      ∃ T, SvR σ.V T (S.rb i) (Mt S - ch S σ + (S.rb i : ℝ)) := by
  intro d
  induction d with
  | zero =>
    intro i hi σ hI
    have hiH : i = S.H := by omega
    subst hiH
    have hrb : S.rb S.H = 0 := by simp [Setting.rb]
    rw [hrb]
    have hsub : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, y = y' := by
      intro y hy y' hy'
      by_contra hne
      have h1 := S.mind y (hI.1.VX hy) y' (hI.1.VX hy') hne
      have h2 := hI.1.diam y hy y' hy'
      have h3 := S.rho_H
      have h1' : (S.Δ : ℝ) ≤ (hammingDist y y' : ℝ) := by exact_mod_cast h1
      unfold Setting.rho at h2
      linarith
    have hch := ch_le S hS hI
    rcases σ.V.eq_empty_or_nonempty with he | ⟨y0, hy0⟩
    · exact ⟨Strategy.done (fun _ => false), SvR.of_empty he _ _ _⟩
    · refine ⟨Strategy.done y0, SvR.done _ (fun x hx => hsub x hx y0 hy0) _ ?_⟩
      rw [Nat.cast_zero]
      linarith
  | succ d ih =>
    intro i hi σ hI
    have hlt : i < S.H := by omega
    have K := ih (i + 1) (by omega)
    obtain ⟨T, hT⟩ := layer_goal2 S hS i hlt K (i + 1) 0 (by omega) (Nat.zero_le _) σ hI
    have e := rb_succ S hlt
    refine ⟨T, hT.mono (by omega) ?_⟩
    rw [e]
    push_cast
    try linarith

/-- **M3b.**  Under `Aux S`, some strategy identifies every codeword of `X` with real cost at most
`594 λ ℓ` and at most `(H+1)²` rounds. -/
theorem identify_cost (S : Setting ι) (hS : Aux S) :
    ∃ T : Strategy ι, ∀ x ∈ S.X, T.result x = x ∧
      (T.cost x : ℝ) ≤ 594 * S.lam * (Fintype.card ι : ℝ) ∧ T.rounds x ≤ (S.H + 1) ^ 2 := by
  obtain ⟨T, hT⟩ := phase_goal2 S hS S.H 0 (by omega) (initSt2 S) (initSt2_inv S)
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hT x hx
  refine ⟨h1, ?_, le_trans h2 (rb_zero_le S)⟩
  rw [ch_init] at h3
  have h5 := rounds_real S hS
  have h4 : ((S.rb 0 : ℕ) : ℝ) ≤ (((S.H + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast rb_zero_le S
  unfold Mt at h3
  linarith

end LocalCount.Adaptive
