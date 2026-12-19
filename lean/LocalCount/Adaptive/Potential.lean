import LocalCount.Defs
import LocalCount.Adaptive.Strategy
import LocalCount.Adaptive.Walks
import LocalCount.Adaptive.Averaging

/-!
# Lemma 7.2(ii): potential, witness walks and the size bound (milestone M3b, stage 1)

Walks live in the type `CW S = ↥S.X` of codewords.  `wgt` is the weight of a labelled walk after
`n` blocks; `Core` and `Cov` describe a witness walk; `trip`, `connect` and `trips` extend it;
`bound_W` is the algebra of Lemma 7.2(ii).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev CW (S : Setting ι) : Type := ↥S.X

def aS (S : Setting ι) (x y : CW S) : ℝ := (hammingDist x.1 y.1 : ℝ)

abbrev LW (S : Setting ι) (T : ℕ) : Type := Σ s : ℕ, (Fin (s + 1) → CW S) × (Fin s → Fin T)

def Dw (S : Setting ι) {s : ℕ} (x : Fin (s + 1) → CW S) (e : Fin s) : Finset ι :=
  Dset (x e.castSucc).1 (x e.succ).1

lemma Dset_comm (x y : ι → Bool) : Dset x y = Dset y x := by
  ext c
  simp only [mem_Dset]
  exact ne_comm

/-- `U_t(ω) = B ∩ ⋃_{e : τ e ≥ t} D_e`. -/
def Uset (S : Setting ι) {T : ℕ} (t : ℕ) (B : Finset ι) (ω : LW S T) : Finset ι :=
  B ∩ ((univ : Finset (Fin ω.1)).filter (fun e => t ≤ (ω.2.2 e : ℕ))).biUnion (Dw S ω.2.1)

def w0 (S : Setting ι) (R : Finset (CW S)) (T : ℕ) (ω : LW S T) : ℝ :=
  (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ T * Real.exp (-(2 * S.lam * stepSum (aS S) ω.2.1))

/-- Weight of `ω` after `n` blocks `Bk 0, …, Bk (n-1)` with sampled sets `Pk 0, …`. -/
def wgt (S : Setting ι) (q : ℝ) (R : Finset (CW S)) (T : ℕ) (Pk Bk : ℕ → Finset ι) (n : ℕ)
    (ω : LW S T) : ℝ :=
  w0 S R T ω * ∏ t ∈ range n, (if Disjoint (Pk t) (Uset S t (Bk t) ω)
    then Real.exp (q * ((Uset S t (Bk t) ω).card : ℝ)) else 0)

def valid (S : Setting ι) (R : Finset (CW S)) (T L : ℕ) : Finset (LW S T) :=
  ((Icc 1 L).sigma (fun s => (univ : Finset ((Fin (s + 1) → CW S) × (Fin s → Fin T))))).filter
    (fun ω => IsWalk R ω.2.1 ∧ Monotone ω.2.2)

lemma hX_sub (S : Setting ι) : ∀ x : CW S,
    ∑ y ∈ (univ : Finset (CW S)).erase x, Real.exp (-(S.lam * aS S x y)) ≤ 1 / 2 := by
  intro x
  have h := S.hX x.1 x.2
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_nbij (fun y : CW S => y.1)
  · intro a ha
    rw [Finset.mem_erase] at ha ⊢
    exact ⟨fun h => ha.1 (Subtype.ext h), a.2⟩
  · exact Subtype.val_injective.injOn
  · intro w hw
    rw [Finset.mem_coe, Finset.mem_erase] at hw
    exact ⟨⟨w, hw.2⟩, by
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨fun h => hw.1 (by rw [← h]), Finset.mem_univ _⟩, rfl⟩
  · intro a _
    rfl

lemma w0_sum (S : Setting ι) (R : Finset (CW S)) (hR : R.Nonempty) {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
    ∑ ω ∈ valid S R T L, w0 S R T ω ≤ 1 / 2 := by
  have := walk_weight_sum_le (aS S) S.lam (hX_sub S) R hR hT L
  refine le_trans (le_of_eq ?_) this
  unfold valid
  rw [Finset.sum_filter, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type]
  rfl

lemma wgt_nonneg (S : Setting ι) (q : ℝ) (R : Finset (CW S)) (T : ℕ) (Pk Bk : ℕ → Finset ι)
    (n : ℕ) (ω : LW S T) : 0 ≤ wgt S q R T Pk Bk n ω := by
  unfold wgt w0
  apply mul_nonneg
  · positivity
  · apply Finset.prod_nonneg
    intro t _
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl

lemma wgt_succ (S : Setting ι) (q : ℝ) (R : Finset (CW S)) (T : ℕ) (Pk Bk : ℕ → Finset ι)
    (n : ℕ) (ω : LW S T) :
    wgt S q R T Pk Bk (n + 1) ω = if Disjoint (Pk n) (Uset S n (Bk n) ω)
      then wgt S q R T Pk Bk n ω * Real.exp (q * ((Uset S n (Bk n) ω).card : ℝ)) else 0 := by
  unfold wgt
  rw [Finset.prod_range_succ, ← mul_assoc]
  split_ifs <;> simp

lemma wgt_congr (S : Setting ι) (q : ℝ) (R : Finset (CW S)) (T : ℕ) {Pk Bk Pk' Bk' : ℕ → Finset ι}
    {n : ℕ} (h : ∀ t < n, Pk t = Pk' t ∧ Bk t = Bk' t) (ω : LW S T) :
    wgt S q R T Pk Bk n ω = wgt S q R T Pk' Bk' n ω := by
  unfold wgt
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  rw [(h t (Finset.mem_range.mp ht)).1, (h t (Finset.mem_range.mp ht)).2]

/-- The averaging step for the potential: a sampled set that does not increase the total weight. -/
lemma potential_step (S : Setting ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (R : Finset (CW S))
    (T L : ℕ) (Pk Bk : ℕ → Finset ι) (n : ℕ) (Bn : Finset ι) :
    ∃ Pn : Finset ι, Pn ⊆ Bn ∧ Pn.card = ⌈q * (Bn.card : ℝ)⌉₊ ∧
      ∑ ω ∈ valid S R T L, wgt S q R T (Function.update Pk n Pn) (Function.update Bk n Bn) (n + 1) ω
        ≤ ∑ ω ∈ valid S R T L, wgt S q R T Pk Bk n ω := by
  obtain ⟨Pn, hP, hc, hs⟩ := averaging Bn hq0 hq1 (valid S R T L) (wgt S q R T Pk Bk n)
    (fun ω _ => wgt_nonneg S q R T Pk Bk n ω) (fun ω => Uset S n Bn ω)
    (fun ω _ => Finset.inter_subset_left)
  refine ⟨Pn, hP, hc, le_trans (le_of_eq ?_) hs⟩
  apply Finset.sum_congr rfl
  intro ω _
  rw [wgt_succ]
  have h1 : wgt S q R T (Function.update Pk n Pn) (Function.update Bk n Bn) n ω
      = wgt S q R T Pk Bk n ω := by
    apply wgt_congr
    intro t ht
    exact ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
  rw [h1, Function.update_self, Function.update_self]

/-! ### Witness walks -/

/-- A witness walk: a walk from `R`, nondecreasing deadlines below `n`, each step missing the
sampled sets up to its deadline. -/
def Core (S : Setting ι) (R : Finset (CW S)) (Pk : ℕ → Finset ι) (n : ℕ) {T s : ℕ}
    (x : Fin (s + 1) → CW S) (τ : Fin s → Fin T) : Prop :=
  IsWalk R x ∧ Monotone τ ∧ (∀ e, (τ e : ℕ) < n) ∧
    ∀ e : Fin s, ∀ t, t ≤ (τ e : ℕ) → Disjoint (Pk t) (Dw S x e)

/-- Coordinates covered by the walk: in some `D_e` and in a block of index at most the deadline. -/
def Cov (S : Setting ι) (Bk : ℕ → Finset ι) {T s : ℕ} (x : Fin (s + 1) → CW S)
    (τ : Fin s → Fin T) : Finset ι :=
  univ.filter (fun c => ∃ e : Fin s, c ∈ Dw S x e ∧ ∃ t, t ≤ (τ e : ℕ) ∧ c ∈ Bk t)

lemma Dw_snoc_castSucc (S : Setting ι) {s : ℕ} (x : Fin (s + 1) → CW S) (y : CW S) (e : Fin s) :
    Dw S (Fin.snoc (α := fun _ => CW S) x y : Fin (s + 1 + 1) → CW S) e.castSucc = Dw S x e := by
  simp only [Dw, Fin.succ_castSucc, Fin.snoc_castSucc]

lemma Dw_snoc_last (S : Setting ι) {s : ℕ} (x : Fin (s + 1) → CW S) (y : CW S) :
    Dw S (Fin.snoc (α := fun _ => CW S) x y : Fin (s + 1 + 1) → CW S) (Fin.last s)
      = Dset (x (Fin.last s)).1 y.1 := by
  simp only [Dw, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]

lemma monotone_snoc {T s : ℕ} {τ : Fin s → Fin T} (d : Fin T) (hτ : Monotone τ)
    (hd : ∀ e, τ e ≤ d) :
    Monotone (Fin.snoc (α := fun _ => Fin T) τ d : Fin (s + 1) → Fin T) := by
  intro i j hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact le_rfl
    | cast j' =>
      exact absurd hij (not_le.mpr (Fin.castSucc_lt_last j'))
  | cast i' =>
    induction j using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact hd i'
    | cast j' =>
      simp only [Fin.snoc_castSucc]
      exact hτ (Fin.castSucc_le_castSucc_iff.mp hij)

lemma snoc_le {T s : ℕ} {τ : Fin s → Fin T} (d : Fin T) (hd : ∀ e, τ e ≤ d) :
    ∀ e, (Fin.snoc (α := fun _ => Fin T) τ d : Fin (s + 1) → Fin T) e ≤ d := by
  intro e
  induction e using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact le_rfl
  | cast e' => simp only [Fin.snoc_castSucc]; exact hd e'

lemma snoc_lt {T s n : ℕ} {τ : Fin s → Fin T} (d : Fin T) (hτ : ∀ e, (τ e : ℕ) < n)
    (hd : (d : ℕ) < n) :
    ∀ e, ((Fin.snoc (α := fun _ => Fin T) τ d : Fin (s + 1) → Fin T) e : ℕ) < n := by
  intro e
  induction e using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact hd
  | cast e' => simp only [Fin.snoc_castSucc]; exact hτ e'

lemma core_mono {S : Setting ι} {R : Finset (CW S)} {Pk : ℕ → Finset ι} {n n' T s : ℕ}
    {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} (h : Core S R Pk n x τ) (hn : n ≤ n') :
    Core S R Pk n' x τ :=
  ⟨h.1, h.2.1, fun e => lt_of_lt_of_le (h.2.2.1 e) hn, h.2.2.2⟩

/-- A single round trip `p → y → p` at the top deadline. -/
lemma trip (S : Setting ι) {R : Finset (CW S)} {Pk Bk : ℕ → Finset ι} {n T s : ℕ} (hn : 1 ≤ n)
    (hnT : n ≤ T) {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} (hC : Core S R Pk n x τ)
    (y : CW S) (hy : x (Fin.last s) ≠ y)
    (hP : ∀ t < n, Disjoint (Pk t) (Dset (x (Fin.last s)).1 y.1)) :
    ∃ (x' : Fin (s + 1 + 1 + 1) → CW S) (τ' : Fin (s + 1 + 1) → Fin T),
      Core S R Pk n x' τ' ∧ x' (Fin.last _) = x (Fin.last s) ∧
      stepSum (aS S) x' = stepSum (aS S) x + 2 * (hammingDist (x (Fin.last s)).1 y.1 : ℝ) ∧
      Cov S Bk x τ ⊆ Cov S Bk x' τ' ∧
      (Dset (x (Fin.last s)).1 y.1 ∩ (range n).biUnion Bk) ⊆ Cov S Bk x' τ' := by
  let d : Fin T := ⟨n - 1, by omega⟩
  have hdn : (d : ℕ) < n := by show n - 1 < n; omega
  have hdle : ∀ e : Fin s, τ e ≤ d := by
    intro e
    have := hC.2.2.1 e
    show (τ e : ℕ) ≤ n - 1
    omega
  set x1 : Fin (s + 1 + 1) → CW S := Fin.snoc (α := fun _ => CW S) x y with hx1
  set τ1 : Fin (s + 1) → Fin T := Fin.snoc (α := fun _ => Fin T) τ d with hτ1
  have hdle1 : ∀ e, τ1 e ≤ d := snoc_le d hdle
  refine ⟨Fin.snoc (α := fun _ => CW S) x1 (x (Fin.last s)),
    Fin.snoc (α := fun _ => Fin T) τ1 d, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, monotone_snoc d (monotone_snoc d hC.2.1 hdle) hdle1,
      snoc_lt d (snoc_lt d hC.2.2.1 hdn) hdn, ?_⟩
    · refine (isWalk_snoc R x1 (x (Fin.last s))).mpr ⟨(isWalk_snoc R x y).mpr ⟨hC.1, hy⟩, ?_⟩
      simp only [hx1, Fin.snoc_last]
      exact hy.symm
    · intro e
      induction e using Fin.lastCases with
      | last =>
        intro t ht
        simp only [Fin.snoc_last] at ht
        rw [Dw_snoc_last]
        have : (Fin.snoc (α := fun _ => CW S) x y : Fin (s + 1 + 1) → CW S) (Fin.last (s + 1))
            = y := Fin.snoc_last _ _
        rw [this, Dset_comm]
        exact hP t (by have : (d : ℕ) = n - 1 := rfl; omega)
      | cast e' =>
        intro t ht
        simp only [Fin.snoc_castSucc] at ht
        rw [Dw_snoc_castSucc]
        induction e' using Fin.lastCases with
        | last =>
          simp only [hτ1, Fin.snoc_last] at ht
          rw [hx1, Dw_snoc_last]
          exact hP t (by have : (d : ℕ) = n - 1 := rfl; omega)
        | cast e'' =>
          simp only [hτ1, Fin.snoc_castSucc] at ht
          rw [hx1, Dw_snoc_castSucc]
          exact hC.2.2.2 e'' t ht
  · simp
  · rw [stepSum_snoc, hx1, stepSum_snoc]
    have h1 : (Fin.snoc (α := fun _ => CW S) x y : Fin (s + 1 + 1) → CW S) (Fin.last (s + 1))
        = y := Fin.snoc_last _ _
    rw [h1]
    unfold aS
    rw [hammingDist_comm y.1 (x (Fin.last s)).1]
    ring
  · intro c hc
    simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨e, hce, t, ht, hcb⟩ := hc
    refine ⟨e.castSucc.castSucc, ?_, t, ?_, hcb⟩
    · rw [Dw_snoc_castSucc, hx1, Dw_snoc_castSucc]; exact hce
    · simp only [hτ1, Fin.snoc_castSucc]; exact ht
  · intro c hc
    rw [Finset.mem_inter, Finset.mem_biUnion] at hc
    obtain ⟨hcD, t, htn, hcb⟩ := hc
    simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨Fin.last (s + 1), ?_, t, ?_, hcb⟩
    · rw [Dw_snoc_last]
      have h1 : (Fin.snoc (α := fun _ => CW S) x y : Fin (s + 1 + 1) → CW S) (Fin.last (s + 1))
          = y := Fin.snoc_last _ _
      rw [h1, Dset_comm]; exact hcD
    · simp only [Fin.snoc_last]
      have : (d : ℕ) = n - 1 := rfl
      have := Finset.mem_range.mp htn
      omega

/-- Connecting step to a new pivot `xn`, at the deadline `n-1`. -/
lemma connect (S : Setting ι) {R : Finset (CW S)} {Pk Bk : ℕ → Finset ι} {n T s : ℕ} (hn : 1 ≤ n)
    (hnT : n ≤ T) {x : Fin (s + 1) → CW S} {τ : Fin s → Fin T} (hC : Core S R Pk n x τ)
    (xn : CW S) (hP : ∀ t < n, Disjoint (Pk t) (Dset (x (Fin.last s)).1 xn.1)) :
    ∃ (s' : ℕ) (x' : Fin (s' + 1) → CW S) (τ' : Fin s' → Fin T),
      Core S R Pk (n + 1) x' τ' ∧ x' (Fin.last s') = xn ∧ s' ≤ s + 1 ∧
      stepSum (aS S) x' ≤ stepSum (aS S) x + (hammingDist (x (Fin.last s)).1 xn.1 : ℝ) ∧
      Cov S Bk x τ ⊆ Cov S Bk x' τ' := by
  by_cases h : x (Fin.last s) = xn
  · refine ⟨s, x, τ, core_mono hC (Nat.le_succ n), h, Nat.le_succ s, ?_, subset_rfl⟩
    have : (0 : ℝ) ≤ (hammingDist (x (Fin.last s)).1 xn.1 : ℝ) := Nat.cast_nonneg _
    linarith
  · let d : Fin T := ⟨n - 1, by omega⟩
    have hdn : (d : ℕ) < n + 1 := by show n - 1 < n + 1; omega
    have hdle : ∀ e : Fin s, τ e ≤ d := by
      intro e
      have := hC.2.2.1 e
      show (τ e : ℕ) ≤ n - 1
      omega
    refine ⟨s + 1, Fin.snoc (α := fun _ => CW S) x xn,
      Fin.snoc (α := fun _ => Fin T) τ d, ⟨?_, monotone_snoc d hC.2.1 hdle,
        snoc_lt d (fun e => lt_trans (hC.2.2.1 e) (Nat.lt_succ_self n)) hdn, ?_⟩, ?_, le_rfl, ?_, ?_⟩
    · exact (isWalk_snoc R x xn).mpr ⟨hC.1, h⟩
    · intro e
      induction e using Fin.lastCases with
      | last =>
        intro t ht
        simp only [Fin.snoc_last] at ht
        rw [Dw_snoc_last]
        exact hP t (by have : (d : ℕ) = n - 1 := rfl; omega)
      | cast e' =>
        intro t ht
        simp only [Fin.snoc_castSucc] at ht
        rw [Dw_snoc_castSucc]
        exact hC.2.2.2 e' t ht
    · simp
    · rw [stepSum_snoc]
      unfold aS
      exact le_rfl
    · intro c hc
      simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      obtain ⟨e, hce, t, ht, hcb⟩ := hc
      refine ⟨e.castSucc, ?_, t, ?_, hcb⟩
      · rw [Dw_snoc_castSucc]; exact hce
      · simp only [Fin.snoc_castSucc]; exact ht

/-- Round trips to every `y ∈ Y`. -/
lemma trips (S : Setting ι) {R : Finset (CW S)} {Pk Bk : ℕ → Finset ι} {n T : ℕ} (hn : 1 ≤ n)
    (hnT : n ≤ T) (Y : Finset (ι → Bool)) (hY : ∀ y ∈ Y, y ∈ S.X) :
    ∀ {s : ℕ} (x : Fin (s + 1) → CW S) (τ : Fin s → Fin T), Core S R Pk n x τ →
      (∀ y ∈ Y, y ≠ (x (Fin.last s)).1 ∧ ∀ t < n, Disjoint (Pk t) (Dset (x (Fin.last s)).1 y)) →
      ∃ (s' : ℕ) (x' : Fin (s' + 1) → CW S) (τ' : Fin s' → Fin T),
        Core S R Pk n x' τ' ∧ x' (Fin.last s') = x (Fin.last s) ∧ s' ≤ s + 2 * Y.card ∧
        stepSum (aS S) x' ≤ stepSum (aS S) x
          + 2 * ∑ y ∈ Y, (hammingDist (x (Fin.last s)).1 y : ℝ) ∧
        Cov S Bk x τ ⊆ Cov S Bk x' τ' ∧
        ∀ y ∈ Y, (Dset (x (Fin.last s)).1 y ∩ (range n).biUnion Bk) ⊆ Cov S Bk x' τ' := by
  induction Y using Finset.induction_on with
  | empty =>
    intro s x τ hC _
    exact ⟨s, x, τ, hC, rfl, by simp, by simp, subset_rfl, by simp⟩
  | insert y0 Y hy0 ih =>
    intro s x τ hC hyp
    obtain ⟨s1, x1, τ1, hC1, hl1, hs1, hst1, hcov1, hall1⟩ := ih
      (fun y hy => hY y (Finset.mem_insert_of_mem hy)) x τ hC
      (fun y hy => hyp y (Finset.mem_insert_of_mem hy))
    have hy0X : y0 ∈ S.X := hY y0 (Finset.mem_insert_self _ _)
    obtain ⟨hne, hdis⟩ := hyp y0 (Finset.mem_insert_self _ _)
    have hne' : x1 (Fin.last s1) ≠ ⟨y0, hy0X⟩ := by
      rw [hl1]
      intro h
      exact hne (congrArg Subtype.val h).symm
    have hdis' : ∀ t < n, Disjoint (Pk t) (Dset (x1 (Fin.last s1)).1 (⟨y0, hy0X⟩ : CW S).1) := by
      intro t ht
      rw [hl1]
      exact hdis t ht
    obtain ⟨x2, τ2, hC2, hl2, hst2, hcov2, hcov2'⟩ := trip S (Bk := Bk) hn hnT hC1 ⟨y0, hy0X⟩ hne' hdis'
    refine ⟨s1 + 1 + 1, x2, τ2, hC2, by rw [hl2, hl1], ?_, ?_, hcov1.trans hcov2, ?_⟩
    · rw [Finset.card_insert_of_notMem hy0]; omega
    · rw [Finset.sum_insert hy0, hst2, hl1]
      have : stepSum (aS S) x1 ≤ stepSum (aS S) x + 2 * ∑ y ∈ Y, (hammingDist (x (Fin.last s)).1 y : ℝ) := hst1
      linarith
    · intro y hy
      rcases Finset.mem_insert.mp hy with h | h
      · subst h
        rw [hl1] at hcov2'
        exact hcov2'
      · exact (hall1 y h).trans hcov2

end LocalCount.Adaptive
