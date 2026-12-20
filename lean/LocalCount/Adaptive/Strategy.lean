import LocalCount.Defs
import LocalCount.Adaptive.Defs
import LocalCount.Adaptive.Combinators
import LocalCount.Adaptive.Averaging

/-!
# Theorem 1.9 strategy, correctness and rounds (milestone M3a)

The strategy of Section 7 is constructed by existence: for a state `σ` satisfying the invariant
`Inv S i j σ` (phase `i`, about to run layer `j`), there is a `Strategy` identifying every word of
`σ.V` within `rb` further rounds.  No potential or cost argument is made (cost is `ℓ` per round).

The abstract data of the strategy (`eps`, `q`, `jstar`) are fields of `Setting`; only
`Σ eps ≤ 1/16`, `0 < q ≤ 1` and `q jstar = 1` are used here.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Coordinates where two words differ. -/
def Dset (x y : ι → Bool) : Finset ι := univ.filter fun c => x c ≠ y c

lemma mem_Dset {x y : ι → Bool} {c : ι} : c ∈ Dset x y ↔ x c ≠ y c := by simp [Dset]

lemma hd_eq (x y : ι → Bool) : hammingDist x y = (Dset x y).card := by
  first | rfl | simp [hammingDist, Dset]

/-- Parameters and hypotheses of the strategy (the paper's (6), `Δ`, and the abstract constants). -/
structure Setting (ι : Type) [Fintype ι] [DecidableEq ι] where
  X : Finset (ι → Bool)
  lam : ℝ
  Δ : ℕ
  eps : ℕ → ℝ
  q : ℕ → ℝ
  jstar : ℕ
  H : ℕ
  lam_pos : 0 < lam
  hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2
  Δ_pos : 1 ≤ Δ
  mind : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y
  eps_nonneg : ∀ j, 0 ≤ eps j
  eps_sum : ∀ m, ∑ j ∈ range m, eps j ≤ 1 / 16
  q_pos : ∀ j, 0 < q j
  q_le : ∀ j, q j ≤ 1
  q_sat : q jstar = 1
  rho_H : (Fintype.card ι : ℝ) / 2 ^ H < Δ

/-- `ρ_i = ℓ / 2^i`. -/
def Setting.rho (_ : Setting ι) (i : ℕ) : ℝ := (Fintype.card ι : ℝ) / 2 ^ i

/-- Round budget of phases `i, …, H-1`: phase `k` takes at most `k + 2` rounds. -/
def Setting.rb (S : Setting ι) (i : ℕ) : ℕ := ∑ k ∈ Ico i S.H, (k + 2)

lemma rho_nonneg (S : Setting ι) (i : ℕ) : 0 ≤ S.rho i :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

lemma rho_succ (S : Setting ι) (i : ℕ) : S.rho (i + 1) = S.rho i / 2 := by
  unfold Setting.rho
  rw [pow_succ, div_mul_eq_div_div]

/-- Solved with cost `ℓ` per round. -/
def Sv (V : Finset (ι → Bool)) (T : Strategy ι) (r : ℕ) : Prop :=
  Solves V T (Fintype.card ι * r) r

lemma Sv.mono {V : Finset (ι → Bool)} {T : Strategy ι} {r r' : ℕ} (h : Sv V T r) (hr : r ≤ r') :
    Sv V T r' :=
  Solves.mono_rounds (Solves.mono_cost h (Nat.mul_le_mul_left _ hr)) hr

lemma Sv.done {V : Finset (ι → Bool)} (y : ι → Bool) (h : ∀ x ∈ V, x = y) (r : ℕ) :
    Sv V (Strategy.done y) r :=
  Solves.mono_rounds (Solves.mono_cost (solves_done h) (Nat.zero_le _)) (Nat.zero_le _)

lemma Sv.ask {V : Finset (ι → Bool)} (Q : Finset ι) (T : (Q → Bool) → Strategy ι) {r : ℕ}
    (h : ∀ a : Q → Bool, Sv (V.filter fun x => ∀ i : Q, x i.1 = a i) (T a) r) :
    Sv V (Strategy.ask Q T) (r + 1) := by
  have h1 := solves_ask h
  refine Solves.mono_cost h1 ?_
  have : Q.card ≤ Fintype.card ι := Finset.card_le_univ Q
  calc Q.card + Fintype.card ι * r ≤ Fintype.card ι + Fintype.card ι * r := by omega
    _ = Fintype.card ι * (r + 1) := by ring

/-! ### Ball bound -/

lemma ball_card (S : Setting ι) {V : Finset (ι → Bool)} (hV : V ⊆ S.X) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hd : ∀ y ∈ V, ∀ y' ∈ V, (hammingDist y y' : ℝ) ≤ ρ) :
    (V.card : ℝ) ≤ Real.exp (S.lam * ρ) := by
  have hE1 : 1 ≤ Real.exp (S.lam * ρ) := Real.one_le_exp (mul_nonneg S.lam_pos.le hρ)
  by_cases hc : V.card ≤ 1
  · calc (V.card : ℝ) ≤ 1 := by exact_mod_cast hc
      _ ≤ _ := hE1
  · have hc' : 1 < V.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hc'
    have hsum := S.hX x (hV hx)
    have hsub : V.erase x ⊆ S.X.erase x := Finset.erase_subset_erase x hV
    have h1 : ∑ z ∈ V.erase x, Real.exp (-(S.lam * (hammingDist x z : ℝ))) ≤ 1 / 2 :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun _ _ _ => (Real.exp_pos _).le)) hsum
    have h2 : ∀ z ∈ V.erase x, Real.exp (-(S.lam * ρ))
        ≤ Real.exp (-(S.lam * (hammingDist x z : ℝ))) := by
      intro z hz
      apply Real.exp_le_exp.mpr
      have := hd x hx z (Finset.mem_of_mem_erase hz)
      nlinarith [S.lam_pos]
    have h3 : (V.erase x).card • Real.exp (-(S.lam * ρ))
        ≤ ∑ z ∈ V.erase x, Real.exp (-(S.lam * (hammingDist x z : ℝ))) :=
      Finset.card_nsmul_le_sum _ _ _ h2
    rw [nsmul_eq_mul, Finset.card_erase_of_mem hx] at h3
    have hcast : (((V.card - 1 : ℕ)) : ℝ) = (V.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hcast] at h3
    have hyx : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have h4 : Real.exp (-(S.lam * (hammingDist x y : ℝ))) ≤ 1 / 2 :=
      le_trans (Finset.single_le_sum
        (f := fun z => Real.exp (-(S.lam * (hammingDist x z : ℝ))))
        (fun _ _ => (Real.exp_pos _).le) hyx) h1
    have h5 : Real.exp (-(S.lam * ρ)) ≤ 1 / 2 := le_trans (h2 y hyx) h4
    have he : Real.exp (-(S.lam * ρ)) * Real.exp (S.lam * ρ) = 1 := by
      rw [← Real.exp_add]; simp
    have hE0 := Real.exp_pos (S.lam * ρ)
    have hE2 : 2 ≤ Real.exp (S.lam * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_right h5 hE0.le]
    have h6 : ((V.card : ℝ) - 1) * Real.exp (-(S.lam * ρ)) ≤ 1 / 2 := le_trans h3 h1
    have h7 : (V.card : ℝ) - 1 ≤ Real.exp (S.lam * ρ) / 2 := by
      calc (V.card : ℝ) - 1
          = ((V.card : ℝ) - 1) * Real.exp (-(S.lam * ρ)) * Real.exp (S.lam * ρ) := by
            rw [mul_assoc, he]; ring
        _ ≤ (1 / 2) * Real.exp (S.lam * ρ) := mul_le_mul_of_nonneg_right h6 hE0.le
        _ = Real.exp (S.lam * ρ) / 2 := by ring
    linarith

/-! ### Step (c): a small hitting set for far pairs (counting argument) -/

lemma step_c (S : Setting ι) {V : Finset (ι → Bool)} (hV : V ⊆ S.X) {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ y ∈ V, ∀ y' ∈ V, (hammingDist y y' : ℝ) ≤ ρ) (A : Finset ι)
    (hfar : ∀ y ∈ V, ∀ y' ∈ V, ρ / 2 < (hammingDist y y' : ℝ) →
      ρ / 4 < ((Dset y y' ∩ A).card : ℝ)) :
    ∃ Q : Finset ι, Q.card ≤ ⌈12 * S.lam * (A.card : ℝ)⌉₊ ∧
      ∀ y ∈ V, ∀ y' ∈ V, ρ / 2 < (hammingDist y y' : ℝ) → (Q ∩ Dset y y').Nonempty := by
  by_cases h12 : 12 * S.lam ≤ 1
  · set W : Finset ((ι → Bool) × (ι → Bool)) :=
      (V ×ˢ V).filter (fun p => ρ / 2 < (hammingDist p.1 p.2 : ℝ)) with hW
    obtain ⟨P, hPA, hPc, hPs⟩ := averaging A (q := 12 * S.lam) (by linarith [S.lam_pos]) h12 W
      (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one) (fun p => Dset p.1 p.2 ∩ A)
      (fun p _ => Finset.inter_subset_right)
    refine ⟨P, hPc.le, ?_⟩
    intro y hy y' hy' hfarr
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hdis : Disjoint P (Dset y y' ∩ A) := by
      rw [Finset.disjoint_left]
      intro c hcP hcD
      have : c ∈ P ∩ Dset y y' := Finset.mem_inter.mpr ⟨hcP, (Finset.mem_inter.mp hcD).1⟩
      rw [hne] at this
      simp at this
    have hmem : (y, y') ∈ W := by
      rw [hW, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hy, hy'⟩, hfarr⟩
    have hlow : Real.exp (3 * S.lam * ρ)
        ≤ Real.exp (12 * S.lam * ((Dset y y' ∩ A).card : ℝ)) := by
      apply Real.exp_le_exp.mpr
      have := hfar y hy y' hy' hfarr
      nlinarith [S.lam_pos]
    let f : (ι → Bool) × (ι → Bool) → ℝ := fun p =>
      if Disjoint P (Dset p.1 p.2 ∩ A)
        then (1 : ℝ) * Real.exp (12 * S.lam * ((Dset p.1 p.2 ∩ A).card : ℝ)) else 0
    have hf0 : ∀ p ∈ W, 0 ≤ f p := by
      intro p _
      by_cases hp : Disjoint P (Dset p.1 p.2 ∩ A)
      · have : f p = (1 : ℝ) * Real.exp (12 * S.lam * ((Dset p.1 p.2 ∩ A).card : ℝ)) := if_pos hp
        rw [this]
        exact (mul_pos one_pos (Real.exp_pos _)).le
      · have : f p = 0 := if_neg hp
        rw [this]
    have hterm := Finset.single_le_sum hf0 hmem
    have hfy : f (y, y') = (1 : ℝ) * Real.exp (12 * S.lam * ((Dset y y' ∩ A).card : ℝ)) :=
      if_pos hdis
    have hfin : (1 : ℝ) * Real.exp (12 * S.lam * ((Dset y y' ∩ A).card : ℝ))
        ≤ ∑ ω ∈ W, (1 : ℝ) := by
      rw [← hfy]
      exact le_trans hterm hPs
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hfin
    have hWc : (W.card : ℝ) ≤ (V.card : ℝ) * (V.card : ℝ) := by
      have : W.card ≤ V.card * V.card := by
        calc W.card ≤ (V ×ˢ V).card := Finset.card_filter_le _ _
          _ = V.card * V.card := Finset.card_product _ _
      exact_mod_cast this
    have hball := ball_card S hV hρ.le hd
    have hEE : Real.exp (S.lam * ρ) * Real.exp (S.lam * ρ) = Real.exp (2 * S.lam * ρ) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcard0 : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    have hbb : (V.card : ℝ) * (V.card : ℝ) ≤ Real.exp (S.lam * ρ) * Real.exp (S.lam * ρ) :=
      mul_le_mul hball hball hcard0 (Real.exp_pos _).le
    have hchain : Real.exp (3 * S.lam * ρ) ≤ Real.exp (2 * S.lam * ρ) := by
      calc Real.exp (3 * S.lam * ρ) ≤ Real.exp (12 * S.lam * ((Dset y y' ∩ A).card : ℝ)) := hlow
        _ = 1 * Real.exp (12 * S.lam * ((Dset y y' ∩ A).card : ℝ)) := by ring
        _ ≤ (W.card : ℝ) := hfin
        _ ≤ _ := hWc
        _ ≤ _ := hbb
        _ = _ := hEE
    have := Real.exp_le_exp.mp hchain
    nlinarith [mul_pos S.lam_pos hρ]
  · refine ⟨A, ?_, ?_⟩
    · have h1 : (A.card : ℝ) ≤ 12 * S.lam * (A.card : ℝ) := by
        have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
        nlinarith
      exact_mod_cast le_trans h1 (Nat.le_ceil _)
    · intro y hy y' hy' hfarr
      have := hfar y hy y' hy' hfarr
      have hpos : 0 < (Dset y y' ∩ A).card := by
        have : (0 : ℝ) < ((Dset y y' ∩ A).card : ℝ) := lt_trans (by linarith) this
        exact_mod_cast this
      rw [Finset.inter_comm]
      exact Finset.card_pos.mp hpos

/-! ### Step (b): the loop -/

lemma loop_exists (Aj : Finset ι) (V : Finset (ι → Bool)) (x : ι → Bool) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∀ n : ℕ, ∀ A0 : Finset ι, A0 ⊆ Aj → (Aj \ A0).card ≤ n →
      ∃ A' : Finset ι, A0 ⊆ A' ∧ A' ⊆ Aj ∧
        ∀ y ∈ V, ((Dset x y ∩ (Aj \ A')).card : ℝ) ≤ θ := by
  intro n
  induction n with
  | zero =>
    intro A0 h0 hc
    refine ⟨A0, subset_rfl, h0, fun y _ => ?_⟩
    have h1 := Finset.card_le_card
      (Finset.inter_subset_right (s₁ := Dset x y) (s₂ := Aj \ A0))
    have : (Dset x y ∩ (Aj \ A0)).card = 0 := by omega
    rw [this]
    simpa using hθ
  | succ n ih =>
    intro A0 h0 hc
    by_cases hall : ∀ y ∈ V, ((Dset x y ∩ (Aj \ A0)).card : ℝ) ≤ θ
    · exact ⟨A0, subset_rfl, h0, hall⟩
    · push_neg at hall
      obtain ⟨y, hy, hlt⟩ := hall
      have hNpos : 0 < (Dset x y ∩ (Aj \ A0)).card := by
        have : (0 : ℝ) < ((Dset x y ∩ (Aj \ A0)).card : ℝ) := lt_of_le_of_lt hθ hlt
        exact_mod_cast this
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hNpos
      have hzAj : z ∈ Aj \ A0 := (Finset.mem_inter.mp hz).2
      have hsub1 : A0 ∪ (Dset x y ∩ (Aj \ A0)) ⊆ Aj := by
        intro c hc'
        rcases Finset.mem_union.mp hc' with h | h
        · exact h0 h
        · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).1
      have hlt2 : (Aj \ (A0 ∪ (Dset x y ∩ (Aj \ A0)))).card < (Aj \ A0).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset
          (Finset.sdiff_subset_sdiff subset_rfl Finset.subset_union_left)]
        exact ⟨z, hzAj, fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_right _ hz)⟩
      obtain ⟨A', h1, h2, h3⟩ := ih (A0 ∪ (Dset x y ∩ (Aj \ A0))) hsub1 (by omega)
      exact ⟨A', Finset.subset_union_left.trans h1, h2, h3⟩

lemma pair_bound {x y y' : ι → Bool} (T : Finset ι) {θ : ℝ}
    (h1 : ((Dset x y ∩ T).card : ℝ) ≤ θ) (h2 : ((Dset x y' ∩ T).card : ℝ) ≤ θ) :
    ((Dset y y' ∩ T).card : ℝ) ≤ 2 * θ := by
  have hsub : Dset y y' ∩ T ⊆ (Dset x y ∩ T) ∪ (Dset x y' ∩ T) := by
    intro c hc
    rw [Finset.mem_inter, mem_Dset] at hc
    rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, mem_Dset, mem_Dset]
    by_cases hxy : x c = y c
    · right
      refine ⟨?_, hc.2⟩
      intro h
      exact hc.1 (by rw [← hxy, h])
    · left
      exact ⟨hxy, hc.2⟩
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (Dset x y ∩ T) (Dset x y' ∩ T)
  have h5 : ((Dset y y' ∩ T).card : ℝ)
      ≤ ((Dset x y ∩ T).card : ℝ) + ((Dset x y' ∩ T).card : ℝ) := by
    exact_mod_cast le_trans h3 h4
  linarith

lemma decomp (A : ℕ → Finset ι) (hA0 : A 0 = univ) (hn : ∀ m, A (m + 1) ⊆ A m) (D : Finset ι) :
    ∀ m : ℕ, D.card ≤ (D ∩ A m).card + ∑ k ∈ range m, (D ∩ (A k \ A (k + 1))).card := by
  intro m
  induction m with
  | zero => simp [hA0]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsub : D ∩ A m ⊆ (D ∩ A (m + 1)) ∪ (D ∩ (A m \ A (m + 1))) := by
      intro c hc
      rw [Finset.mem_inter] at hc
      rw [Finset.mem_union, Finset.mem_inter, Finset.mem_inter, Finset.mem_sdiff]
      by_cases h : c ∈ A (m + 1)
      · exact Or.inl ⟨hc.1, h⟩
      · exact Or.inr ⟨hc.1, hc.2, h⟩
    have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega

/-! ### State and invariant -/

/-- The strategy state.  `V` version space, `A j` the coordinate sets, `Bl j` the union of blocks
presented to layer `j`, `Pq j` the union of the sets queried by layer `j`, `Rt j` the root set of
layer `j` (the version space when layer `j` started), `Qd` all queried coordinates. -/
structure St (ι : Type) where
  V : Finset (ι → Bool)
  A : ℕ → Finset ι
  Bl : ℕ → Finset ι
  Pq : ℕ → Finset ι
  Rt : ℕ → Finset (ι → Bool)
  Qd : Finset ι

/-- Invariant in phase `i` just before layer `j` runs. -/
structure Inv (S : Setting ι) (i j : ℕ) (σ : St ι) : Prop where
  VX : σ.V ⊆ S.X
  agree : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, ∀ c ∈ σ.Qd, y c = y' c
  A0 : σ.A 0 = univ
  nest : ∀ m, σ.A (m + 1) ⊆ σ.A m
  blA : ∀ m, σ.Bl m ⊆ σ.A m
  PqBl : ∀ m, σ.Pq m ⊆ σ.Bl m
  PqQ : ∀ m, σ.Pq m ⊆ σ.Qd
  sat : σ.Pq S.jstar = σ.Bl S.jstar
  diam : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, (hammingDist y y' : ℝ) ≤ S.rho i
  done : ∀ m, m < j → m < S.jstar → ∀ y ∈ σ.V, ∀ y' ∈ σ.V,
    ((Dset y y' ∩ (σ.A m \ σ.A (m + 1))).card : ℝ) ≤ 2 * S.eps m * S.rho i

lemma diam_decomp {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ) (m : ℕ) (hm : m ≤ j)
    (hmj : m ≤ S.jstar) {y : ι → Bool} (hy : y ∈ σ.V) {y' : ι → Bool} (hy' : y' ∈ σ.V) :
    (hammingDist y y' : ℝ) ≤ ((Dset y y' ∩ σ.A m).card : ℝ) + S.rho i / 8 := by
  have h := decomp σ.A hI.A0 hI.nest (Dset y y') m
  have h' : ((Dset y y').card : ℝ) ≤ ((Dset y y' ∩ σ.A m).card : ℝ)
      + ∑ k ∈ range m, ((Dset y y' ∩ (σ.A k \ σ.A (k + 1))).card : ℝ) := by
    exact_mod_cast h
  have hs : ∑ k ∈ range m, ((Dset y y' ∩ (σ.A k \ σ.A (k + 1))).card : ℝ)
      ≤ ∑ k ∈ range m, 2 * S.eps k * S.rho i := by
    apply Finset.sum_le_sum
    intro k hk
    rw [Finset.mem_range] at hk
    exact hI.done k (by omega) (by omega) y hy y' hy'
  have hs2 : ∑ k ∈ range m, 2 * S.eps k * S.rho i = 2 * (∑ k ∈ range m, S.eps k) * S.rho i := by
    rw [Finset.mul_sum, Finset.sum_mul]
  have hr := rho_nonneg S i
  have he := S.eps_sum m
  rw [hs2] at hs
  have : 2 * (∑ k ∈ range m, S.eps k) * S.rho i ≤ S.rho i / 8 := by nlinarith
  rw [hd_eq]
  linarith

lemma inv_next {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ)
    (hd : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, (hammingDist y y' : ℝ) ≤ S.rho (i + 1)) :
    Inv S (i + 1) 0 σ :=
  { hI with diam := hd, done := fun m hm => absurd hm (Nat.not_lt_zero _) }

/-- After the query of step (a). -/
def afterA (i j : ℕ) (σ : St ι) (P : Finset ι) (a : P → Bool) : St ι where
  V := σ.V.filter fun y => ∀ c : P, y c.1 = a c
  A := σ.A
  Bl := fun m => if m = j then σ.A j else σ.Bl m
  Pq := fun m => if m = j then σ.Pq j ∪ P else σ.Pq m
  Rt := fun m => if j = i ∧ m = j then σ.V else σ.Rt m
  Qd := σ.Qd ∪ P

lemma afterA_inv {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ) {P : Finset ι}
    (a : P → Bool) (hP : P ⊆ σ.A j \ σ.Bl j) (hsat : j = S.jstar → σ.A j \ σ.Bl j ⊆ P) :
    Inv S i j (afterA i j σ P a) ∧ (afterA i j σ P a).Bl j = (afterA i j σ P a).A j ∧
      (j = S.jstar → (afterA i j σ P a).A j ⊆ (afterA i j σ P a).Qd) := by
  have hPA : P ⊆ σ.A j := hP.trans Finset.sdiff_subset
  have hInv : Inv S i j (afterA i j σ P a) := by
    refine ⟨?_, ?_, hI.A0, hI.nest, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Finset.filter_subset _ _).trans hI.VX
    · intro y hy y' hy' c hc
      simp only [afterA, Finset.mem_filter] at hy hy'
      simp only [afterA, Finset.mem_union] at hc
      rcases hc with hc | hc
      · exact hI.agree y hy.1 y' hy'.1 c hc
      · rw [hy.2 ⟨c, hc⟩, hy'.2 ⟨c, hc⟩]
    · intro m
      show (if m = j then σ.A j else σ.Bl m) ⊆ σ.A m
      by_cases c : m = j
      · subst c; simp
      · simp only [c, if_false]; exact hI.blA m
    · intro m
      show (if m = j then σ.Pq j ∪ P else σ.Pq m) ⊆ (if m = j then σ.A j else σ.Bl m)
      by_cases c : m = j
      · subst c
        simp only [if_true]
        exact Finset.union_subset ((hI.PqBl m).trans (hI.blA m)) hPA
      · simp only [c, if_false]; exact hI.PqBl m
    · intro m
      show (if m = j then σ.Pq j ∪ P else σ.Pq m) ⊆ σ.Qd ∪ P
      by_cases c : m = j
      · subst c
        simp only [if_true]
        exact Finset.union_subset ((hI.PqQ m).trans Finset.subset_union_left) Finset.subset_union_right
      · simp only [c, if_false]; exact (hI.PqQ m).trans Finset.subset_union_left
    · show (if S.jstar = j then σ.Pq j ∪ P else σ.Pq S.jstar)
          = (if S.jstar = j then σ.A j else σ.Bl S.jstar)
      by_cases c : S.jstar = j
      · simp only [c, if_true]
        have hs := hI.sat
        rw [c] at hs
        rw [hs]
        apply Finset.Subset.antisymm
        · exact Finset.union_subset (hI.blA j) hPA
        · intro x hx
          by_cases hb : x ∈ σ.Bl j
          · exact Finset.mem_union_left _ hb
          · exact Finset.mem_union_right _ (hsat c.symm (Finset.mem_sdiff.mpr ⟨hx, hb⟩))
      · simp only [c, if_false]; exact hI.sat
    · intro y hy y' hy'
      exact hI.diam y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1
    · intro m hm hmj y hy y' hy'
      exact hI.done m hm hmj y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1
  have hBl : (afterA i j σ P a).Bl j = (afterA i j σ P a).A j := by
    show (if j = j then σ.A j else σ.Bl j) = σ.A j
    simp
  refine ⟨hInv, hBl, ?_⟩
  intro hj
  have h1 := hInv.sat
  have h2 : (afterA i j σ P a).Pq S.jstar ⊆ (afterA i j σ P a).Qd := hInv.PqQ _
  rw [h1, ← hj, hBl] at h2
  exact h2

/-- After step (b): the new `A (j+1)`. -/
def afterB (j : ℕ) (σ : St ι) (A' : Finset ι) : St ι :=
  { σ with A := fun m => if m = j + 1 then A' else σ.A m }

lemma afterB_inv {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ) (hj : j < S.jstar)
    {A' : Finset ι} (h1 : σ.A (j + 1) ⊆ A') (h2 : A' ⊆ σ.A j)
    (hb : ∀ y ∈ σ.V, ∀ y' ∈ σ.V,
      ((Dset y y' ∩ (σ.A j \ A')).card : ℝ) ≤ 2 * S.eps j * S.rho i) :
    Inv S i (j + 1) (afterB j σ A') := by
  refine ⟨hI.VX, hI.agree, ?_, ?_, ?_, hI.PqBl, hI.PqQ, hI.sat, hI.diam, ?_⟩
  · show (if (0 : ℕ) = j + 1 then A' else σ.A 0) = univ
    rw [if_neg (by omega)]; exact hI.A0
  · intro m
    show (if m + 1 = j + 1 then A' else σ.A (m + 1)) ⊆ (if m = j + 1 then A' else σ.A m)
    by_cases c1 : m + 1 = j + 1
    · have hm : m = j := by omega
      subst hm
      rw [if_pos c1, if_neg (by omega)]
      exact h2
    · by_cases c2 : m = j + 1
      · rw [if_neg c1, if_pos c2]
        subst c2
        exact (hI.nest _).trans h1
      · rw [if_neg c1, if_neg c2]
        exact hI.nest m
  · intro m
    show σ.Bl m ⊆ (if m = j + 1 then A' else σ.A m)
    by_cases c : m = j + 1
    · rw [if_pos c]; subst c; exact (hI.blA _).trans h1
    · rw [if_neg c]; exact hI.blA m
  · intro m hm hmj y hy y' hy'
    show ((Dset y y' ∩ ((if m = j + 1 then A' else σ.A m)
        \ (if m + 1 = j + 1 then A' else σ.A (m + 1)))).card : ℝ) ≤ 2 * S.eps m * S.rho i
    by_cases c : m = j
    · subst c
      rw [if_neg (by omega), if_pos rfl]
      exact hb y hy y' hy'
    · have hmj' : m < j := by omega
      rw [if_neg (by omega), if_neg (by omega)]
      exact hI.done m hmj' hmj y hy y' hy'

/-- After the query of step (c). -/
def afterC (σ : St ι) (Q : Finset ι) (a : Q → Bool) : St ι :=
  { σ with V := σ.V.filter (fun y => ∀ c : Q, y c.1 = a c), Qd := σ.Qd ∪ Q }

lemma afterC_inv {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ) (Q : Finset ι)
    (a : Q → Bool) : Inv S i j (afterC σ Q a) := by
  refine ⟨?_, ?_, hI.A0, hI.nest, hI.blA, hI.PqBl, ?_, hI.sat, ?_, ?_⟩
  · exact (Finset.filter_subset _ _).trans hI.VX
  · intro y hy y' hy' c hc
    simp only [afterC, Finset.mem_filter] at hy hy'
    simp only [afterC, Finset.mem_union] at hc
    rcases hc with hc | hc
    · exact hI.agree y hy.1 y' hy'.1 c hc
    · rw [hy.2 ⟨c, hc⟩, hy'.2 ⟨c, hc⟩]
  · intro m
    exact (hI.PqQ m).trans Finset.subset_union_left
  · intro y hy y' hy'
    exact hI.diam y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1
  · intro m hm hmj y hy y' hy'
    exact hI.done m hm hmj y (Finset.mem_filter.mp hy).1 y' (Finset.mem_filter.mp hy').1

lemma sat_diam {S : Setting ι} {i j : ℕ} {σ : St ι} (hI : Inv S i j σ) (hj : j = S.jstar)
    (hQ : σ.A j ⊆ σ.Qd) :
    ∀ y ∈ σ.V, ∀ y' ∈ σ.V, (hammingDist y y' : ℝ) ≤ S.rho (i + 1) := by
  subst hj
  intro y hy y' hy'
  have h := diam_decomp hI S.jstar le_rfl le_rfl hy hy'
  have h0 : Dset y y' ∩ σ.A S.jstar = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    rw [Finset.mem_inter, mem_Dset] at hc
    exact hc.1 (hI.agree y hy y' hy' c (hQ hc.2))
  rw [h0] at h
  have := rho_nonneg S i
  rw [rho_succ]
  simp at h
  linarith

/-! ### Layers and phases -/

theorem layer_goal (S : Setting ι) (i : ℕ)
    (K : ∀ σ : St ι, Inv S (i + 1) 0 σ → ∃ T, Sv σ.V T (S.rb (i + 1))) :
    ∀ k j : ℕ, j + k = i + 1 → j ≤ S.jstar → ∀ σ : St ι, Inv S i j σ →
      ∃ T, Sv σ.V T ((k + 1) + S.rb (i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro j hjk hj σ hI
    have hj' : j = i + 1 := by omega
    subst hj'
    have hρi := rho_nonneg S i
    by_cases hρ : 0 < S.rho i
    · have hfar : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, S.rho i / 2 < (hammingDist y y' : ℝ) →
          S.rho i / 4 < ((Dset y y' ∩ σ.A (i + 1)).card : ℝ) := by
        intro y hy y' hy' hd
        have := diam_decomp hI (i + 1) le_rfl hj hy hy'
        linarith
      obtain ⟨Q, hQc, hQm⟩ := step_c S hI.VX hρ hI.diam (σ.A (i + 1)) hfar
      have hall : ∀ a : Q → Bool,
          ∃ T, Sv (σ.V.filter fun y => ∀ c : Q, y c.1 = a c) T (S.rb (i + 1)) := by
        intro a
        have hI1 := afterC_inv hI Q a
        have hI2 : Inv S (i + 1) 0 (afterC σ Q a) := by
          apply inv_next hI1
          intro y hy y' hy'
          by_contra hlt
          rw [not_le, rho_succ] at hlt
          have hy1 := (Finset.mem_filter.mp hy)
          have hy2 := (Finset.mem_filter.mp hy')
          obtain ⟨c, hc⟩ := hQm y hy1.1 y' hy2.1 hlt
          rw [Finset.mem_inter, mem_Dset] at hc
          exact hc.2 ((hy1.2 ⟨c, hc.1⟩).trans (hy2.2 ⟨c, hc.1⟩).symm)
        exact K (afterC σ Q a) hI2
      choose Ts hTs using hall
      exact ⟨Strategy.ask Q Ts, (Sv.ask Q Ts hTs).mono (by omega)⟩
    · have hρ0 : S.rho i ≤ 0 := not_lt.mp hρ
      have hI2 : Inv S (i + 1) 0 σ := by
        apply inv_next hI
        intro y hy y' hy'
        have := hI.diam y hy y' hy'
        rw [rho_succ]
        linarith
      obtain ⟨T, hT⟩ := K σ hI2
      exact ⟨T, hT.mono (by omega)⟩
  | succ k ih =>
    intro j hjk hj σ hI
    have hB : (σ.A j \ σ.Bl j) = σ.A j \ σ.Bl j := rfl
    obtain ⟨P, hPB, hPc, -⟩ := averaging (σ.A j \ σ.Bl j) (q := S.q j) (S.q_pos j) (S.q_le j)
      (∅ : Finset Unit) (fun _ => (0 : ℝ)) (by intro ω hω; simp at hω) (fun _ => (∅ : Finset ι))
      (by intro ω hω; simp at hω)
    have hsat : j = S.jstar → σ.A j \ σ.Bl j ⊆ P := by
      intro hjs
      have hq1 : S.q j = 1 := by rw [hjs]; exact S.q_sat
      rw [hq1] at hPc
      have hPc' : P.card = (σ.A j \ σ.Bl j).card := by
        rw [hPc]; simp
      have := Finset.eq_of_subset_of_card_le hPB (le_of_eq hPc'.symm)
      rw [this]
    have hall : ∀ a : P → Bool, ∃ T, Sv (σ.V.filter fun y => ∀ c : P, y c.1 = a c) T
        ((k + 1) + S.rb (i + 1)) := by
      intro a
      obtain ⟨hI1, hBl1, hsatQ⟩ := afterA_inv hI a hPB hsat
      by_cases hjs : j = S.jstar
      · have hI2 : Inv S (i + 1) 0 (afterA i j σ P a) :=
          inv_next hI1 (sat_diam hI1 hjs (hsatQ hjs))
        obtain ⟨T, hT⟩ := K (afterA i j σ P a) hI2
        exact ⟨T, hT.mono (by omega)⟩
      · have hjlt : j < S.jstar := lt_of_le_of_ne hj hjs
        have hθ : 0 ≤ S.eps j * S.rho i := mul_nonneg (S.eps_nonneg j) (rho_nonneg S i)
        obtain ⟨A', hA1, hA2, hA3⟩ := loop_exists ((afterA i j σ P a).A j) (afterA i j σ P a).V
          (fun _ => false) hθ _ ((afterA i j σ P a).A (j + 1)) (hI1.nest j) le_rfl
        have hb : ∀ y ∈ (afterA i j σ P a).V, ∀ y' ∈ (afterA i j σ P a).V,
            ((Dset y y' ∩ ((afterA i j σ P a).A j \ A')).card : ℝ) ≤ 2 * S.eps j * S.rho i := by
          intro y hy y' hy'
          have := pair_bound ((afterA i j σ P a).A j \ A') (hA3 y hy) (hA3 y' hy')
          calc _ ≤ 2 * (S.eps j * S.rho i) := this
            _ = _ := by ring
        have hI2 := afterB_inv hI1 hjlt hA1 hA2 hb
        obtain ⟨T, hT⟩ := ih (j + 1) (by omega) (by omega) _ hI2
        exact ⟨T, hT.mono (by omega)⟩
    choose Ts hTs using hall
    exact ⟨Strategy.ask P Ts, (Sv.ask P Ts hTs).mono (by omega)⟩

lemma rb_succ (S : Setting ι) {i : ℕ} (hi : i < S.H) : S.rb i = (i + 2) + S.rb (i + 1) := by
  unfold Setting.rb
  rw [Finset.sum_eq_sum_Ico_succ_bot hi]

theorem phase_goal (S : Setting ι) :
    ∀ d i : ℕ, i + d = S.H → ∀ σ : St ι, Inv S i 0 σ → ∃ T, Sv σ.V T (S.rb i) := by
  intro d
  induction d with
  | zero =>
    intro i hi σ hI
    have hiH : i = S.H := by omega
    rw [hiH] at hI
    have hrb : S.rb i = 0 := by rw [hiH]; simp [Setting.rb]
    rw [hrb]
    have hsub : ∀ y ∈ σ.V, ∀ y' ∈ σ.V, y = y' := by
      intro y hy y' hy'
      by_contra hne
      have h1 := S.mind y (hI.VX hy) y' (hI.VX hy') hne
      have h2 := hI.diam y hy y' hy'
      have h3 := S.rho_H
      have h1' : (S.Δ : ℝ) ≤ (hammingDist y y' : ℝ) := by exact_mod_cast h1
      unfold Setting.rho at h2
      linarith
    rcases σ.V.eq_empty_or_nonempty with he | ⟨y0, hy0⟩
    · exact ⟨Strategy.done (fun _ => false), Sv.done _ (by intro x hx; rw [he] at hx; simp at hx) 0⟩
    · exact ⟨Strategy.done y0, Sv.done _ (fun x hx => hsub x hx y0 hy0) 0⟩
  | succ d ih =>
    intro i hi σ hI
    have hlt : i < S.H := by omega
    have K := ih (i + 1) (by omega)
    obtain ⟨T, hT⟩ := layer_goal S i K (i + 1) 0 (by omega) (Nat.zero_le _) σ hI
    exact ⟨T, hT.mono (by have := rb_succ S hlt; omega)⟩

/-- The initial state. -/
def initSt (S : Setting ι) : St ι where
  V := S.X
  A := fun m => if m = 0 then univ else ∅
  Bl := fun _ => ∅
  Pq := fun _ => ∅
  Rt := fun _ => ∅
  Qd := ∅

lemma initSt_inv (S : Setting ι) : Inv S 0 0 (initSt S) := by
  refine ⟨subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _ y' _ c hc
    simp [initSt] at hc
  · simp [initSt]
  · intro m
    simp [initSt]
  · intro m
    simp [initSt]
  · intro m
    simp [initSt]
  · intro m
    simp [initSt]
  · simp [initSt]
  · intro y _ y' _
    have h : (hammingDist y y' : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast hammingDist_le_card_fintype
    unfold Setting.rho
    simpa using h
  · intro m hm
    exact absurd hm (Nat.not_lt_zero _)

lemma rb_zero_le (S : Setting ι) : S.rb 0 ≤ (S.H + 1) ^ 2 := by
  unfold Setting.rb
  have : ∀ m : ℕ, ∑ k ∈ Ico 0 m, (k + 2) ≤ (m + 1) ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (Nat.zero_le _)]
      nlinarith
  exact this S.H

/-- **M3a.**  Under the λ-form hypothesis (6), there is a strategy identifying every codeword of `X`
within `ℓ (H+1)²` cost and `(H+1)²` rounds, for any `H` with `ℓ / 2^H < Δ`. -/
theorem identify (S : Setting ι) :
    ∃ T : Strategy ι, ∀ x ∈ S.X, T.result x = x ∧
      T.cost x ≤ Fintype.card ι * (S.H + 1) ^ 2 ∧ T.rounds x ≤ (S.H + 1) ^ 2 := by
  obtain ⟨T, hT⟩ := phase_goal S S.H 0 (by omega) (initSt S) (initSt_inv S)
  have hT' := hT.mono (rb_zero_le S)
  exact ⟨T, fun x hx => hT' x hx⟩

end LocalCount.Adaptive
