import LocalCount.L4Plus.Height

/-!
# L4+ package A, part 2: the largest minimizer, from heights alone

For a `HeightData` `D`, a real `R` and a subspace `W`, we construct `U R W` (the largest minimizer of
`pot D.ld R` among subspaces of `W`) and `Phi R W` (the minimum), without assuming that a
minimum is attained.

Route. For each rank `j` that occurs inside `W`, take a subspace `rep W j` of least natural height
(`Nat.find`). The potential of a rank-`j` subspace is `ld - j log R`, so `rep W j` minimizes the
potential at rank `j`. Among the finitely many ranks (at most `m`), minimize the potential of the
representative, then maximize the rank among the tied ranks. Largestness follows from
submodularity of the potential and `eq_of_le_of_finrank_le`; nesting follows from submodularity too.
-/

open LocalCount.Level

noncomputable section
open Classical

namespace LocalCount.L4Plus

namespace HeightData

section Construction

variable (D : HeightData) {m : ℕ}

theorem dim_le (V : Sub m) : dim V ≤ m := by
  have h : dim V ≤ Module.finrank ℚ (Vec m) := Submodule.finrank_le V
  have h2 : Module.finrank ℚ (Vec m) = m := by
    first
      | simp
      | exact Module.finrank_fin_fun ℚ
  omega

/-- Rank `j` occurs among the subspaces of `W`. -/
def Feas (W : Sub m) (j : ℕ) : Prop := ∃ V : Sub m, V ≤ W ∧ dim V = j

theorem exists_rank_min (W : Sub m) (j : ℕ) (hj : Feas W j) :
    ∃ V : Sub m, V ≤ W ∧ dim V = j ∧
      ∀ V' : Sub m, V' ≤ W → dim V' = j → D.H V ≤ D.H V' := by
  have hex : ∃ h : ℕ, ∃ V : Sub m, V ≤ W ∧ dim V = j ∧ D.H V = h := by
    obtain ⟨V, h1, h2⟩ := hj
    exact ⟨D.H V, V, h1, h2, rfl⟩
  obtain ⟨V, hV1, hV2, hV3⟩ := Nat.find_spec hex
  refine ⟨V, hV1, hV2, fun V' h1 h2 => ?_⟩
  rw [hV3]
  exact Nat.find_min' hex ⟨V', h1, h2, rfl⟩

/-- A subspace of `W` of rank `j` and least height among those (junk value if `j` does not occur). -/
def rep (W : Sub m) (j : ℕ) : Sub m :=
  if h : Feas W j then Classical.choose (D.exists_rank_min W j h) else ⊥

theorem rep_spec (W : Sub m) (j : ℕ) (h : Feas W j) :
    D.rep W j ≤ W ∧ dim (D.rep W j) = j ∧
      ∀ V' : Sub m, V' ≤ W → dim V' = j → D.H (D.rep W j) ≤ D.H V' := by
  have e : D.rep W j = Classical.choose (D.exists_rank_min W j h) := dif_pos h
  rw [e]
  exact Classical.choose_spec (D.exists_rank_min W j h)

theorem pot_rep_le (R : ℝ) (W : Sub m) {V : Sub m} (hV : V ≤ W) :
    pot D.ld R (D.rep W (dim V)) ≤ pot D.ld R V := by
  obtain ⟨_, h2, h3⟩ := D.rep_spec W (dim V) ⟨V, hV, rfl⟩
  have h4 := D.ld_mono (h3 V hV rfl)
  unfold pot
  rw [h2]
  linarith

theorem exists_star (R : ℝ) (W : Sub m) :
    ∃ j : ℕ, Feas W j ∧
      (∀ j', Feas W j' → pot D.ld R (D.rep W j) ≤ pot D.ld R (D.rep W j')) ∧
      ∀ j', Feas W j' → pot D.ld R (D.rep W j') = pot D.ld R (D.rep W j) → j' ≤ j := by
  have h0 : Feas W 0 := ⟨⊥, bot_le, by simp [dim]⟩
  obtain ⟨T, hmem⟩ : ∃ T : Finset ℕ, ∀ j, j ∈ T ↔ Feas W j := by
    refine ⟨(Finset.range (m + 1)).filter (fun j => Feas W j), fun j => ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · exact fun h => h.2
    · intro h
      obtain ⟨V, hV1, hV2⟩ := h
      refine ⟨?_, ⟨V, hV1, hV2⟩⟩
      have := dim_le V
      omega
  obtain ⟨x, hxT, hx⟩ := Finset.exists_min_image T (fun j => pot D.ld R (D.rep W j))
    ⟨0, (hmem 0).2 h0⟩
  obtain ⟨T', hT'⟩ : ∃ T' : Finset ℕ, ∀ j, j ∈ T' ↔
      (Feas W j ∧ pot D.ld R (D.rep W j) = pot D.ld R (D.rep W x)) := by
    refine ⟨T.filter (fun j => pot D.ld R (D.rep W j) = pot D.ld R (D.rep W x)), fun j => ?_⟩
    rw [Finset.mem_filter, hmem]
  obtain ⟨y, hyT', hy⟩ := Finset.exists_max_image T' (fun j : ℕ => j)
    ⟨x, (hT' x).2 ⟨(hmem x).1 hxT, rfl⟩⟩
  obtain ⟨hyF, hyE⟩ := (hT' y).1 hyT'
  refine ⟨y, hyF, fun j' hj' => ?_, fun j' hj' heq => ?_⟩
  · rw [hyE]
    exact hx j' ((hmem j').2 hj')
  · exact hy j' ((hT' j').2 ⟨hj', heq.trans hyE⟩)

/-- The rank of the largest minimizer. -/
def jstar (R : ℝ) (W : Sub m) : ℕ := Classical.choose (D.exists_star R W)

theorem jstar_spec (R : ℝ) (W : Sub m) :
    Feas W (D.jstar R W) ∧
      (∀ j', Feas W j' →
        pot D.ld R (D.rep W (D.jstar R W)) ≤ pot D.ld R (D.rep W j')) ∧
      ∀ j', Feas W j' →
        pot D.ld R (D.rep W j') = pot D.ld R (D.rep W (D.jstar R W)) → j' ≤ D.jstar R W :=
  Classical.choose_spec (D.exists_star R W)

/-- The largest minimizer of the potential among subspaces of `W`. -/
def U (R : ℝ) (W : Sub m) : Sub m := D.rep W (D.jstar R W)

/-- The minimum of the potential among subspaces of `W`. -/
def Phi (R : ℝ) (W : Sub m) : ℝ := pot D.ld R (D.U R W)

theorem U_le_gen (R : ℝ) (W : Sub m) : D.U R W ≤ W :=
  (D.rep_spec W _ (D.jstar_spec R W).1).1

theorem dim_U (R : ℝ) (W : Sub m) : dim (D.U R W) = D.jstar R W :=
  (D.rep_spec W _ (D.jstar_spec R W).1).2.1

theorem pot_U_gen (R : ℝ) (W : Sub m) : pot D.ld R (D.U R W) = D.Phi R W := rfl

theorem Phi_le_gen (R : ℝ) (W : Sub m) {V : Sub m} (hV : V ≤ W) :
    D.Phi R W ≤ pot D.ld R V := by
  have h1 := (D.jstar_spec R W).2.1 (dim V) ⟨V, hV, rfl⟩
  have h2 := D.pot_rep_le R W hV
  exact h1.trans h2

theorem U_largest_gen (R : ℝ) (W : Sub m) {V : Sub m} (hV : V ≤ W)
    (hP : pot D.ld R V = D.Phi R W) : V ≤ D.U R W := by
  have hU := D.U_le_gen R W
  have hSW : V ⊔ D.U R W ≤ W := sup_le hV hU
  have hmW : V ⊓ D.U R W ≤ W := inf_le_left.trans hV
  have hmeet := D.Phi_le_gen R W hmW
  have hjoin := D.Phi_le_gen R W hSW
  have hsub := D.pot_submod R V (D.U R W)
  have hPU : pot D.ld R (D.U R W) = D.Phi R W := rfl
  have hSeq : pot D.ld R (V ⊔ D.U R W) = D.Phi R W := by linarith
  obtain ⟨_, hmin, hmax⟩ := D.jstar_spec R W
  have hfe : Feas W (dim (V ⊔ D.U R W)) := ⟨V ⊔ D.U R W, hSW, rfl⟩
  have h1 := D.pot_rep_le R W hSW
  have h2 := hmin _ hfe
  have hstar : pot D.ld R (D.rep W (D.jstar R W)) = D.Phi R W := rfl
  have hle : dim (V ⊔ D.U R W) ≤ D.jstar R W := by
    apply hmax _ hfe
    linarith
  have hdU := D.dim_U R W
  have heq : D.U R W = V ⊔ D.U R W := by
    apply Submodule.eq_of_le_of_finrank_le le_sup_right
    show dim (V ⊔ D.U R W) ≤ dim (D.U R W)
    omega
  calc V ≤ V ⊔ D.U R W := le_sup_left
    _ = D.U R W := heq.symm

theorem U_mono_gen (R : ℝ) {W' W : Sub m} (h : W' ≤ W) : D.U R W' ≤ D.U R W := by
  have hAW' := D.U_le_gen R W'
  have hBW := D.U_le_gen R W
  have hAW : D.U R W' ≤ W := hAW'.trans h
  have hmW' : D.U R W' ⊓ D.U R W ≤ W' := inf_le_left.trans hAW'
  have hsW : D.U R W' ⊔ D.U R W ≤ W := sup_le hAW hBW
  have h1 := D.Phi_le_gen R W' hmW'
  have h2 := D.Phi_le_gen R W hsW
  have hsub := D.pot_submod R (D.U R W') (D.U R W)
  have hA : pot D.ld R (D.U R W') = D.Phi R W' := rfl
  have hB : pot D.ld R (D.U R W) = D.Phi R W := rfl
  have hle : pot D.ld R (D.U R W' ⊔ D.U R W) = D.Phi R W := by linarith
  have h3 := D.U_largest_gen R W hsW hle
  exact le_sup_left.trans h3

/-- Uniqueness: a minimizer that contains every minimizer is `U R W`. -/
theorem U_unique (R : ℝ) (W : Sub m) {U' : Sub m} (hU' : U' ≤ W)
    (hP : pot D.ld R U' = D.Phi R W)
    (hmax : ∀ V : Sub m, V ≤ W → pot D.ld R V = D.Phi R W → V ≤ U') : U' = D.U R W :=
  le_antisymm (D.U_largest_gen R W hU' hP) (hmax _ (D.U_le_gen R W) rfl)

/-- Existence of a largest minimizer, stated without reference to `U` and `Phi`. -/
theorem exists_largest_minimizer (R : ℝ) (W : Sub m) :
    ∃ U' : Sub m, U' ≤ W ∧ (∀ V : Sub m, V ≤ W → pot D.ld R U' ≤ pot D.ld R V) ∧
      ∀ V : Sub m, V ≤ W → (∀ V' : Sub m, V' ≤ W → pot D.ld R V ≤ pot D.ld R V') → V ≤ U' := by
  refine ⟨D.U R W, D.U_le_gen R W, fun V hV => D.Phi_le_gen R W hV, fun V hV hmin => ?_⟩
  apply D.U_largest_gen R W hV
  exact le_antisymm (hmin _ (D.U_le_gen R W)) (D.Phi_le_gen R W hV)

end Construction

section Fields

variable (D : HeightData)

/-- Field `Phi_le` of `LatticeFacts`. -/
theorem Phi_le : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W V : Sub m, V ≤ W →
    D.Phi R W ≤ pot D.ld R V := by
  intro m R _ W V hV
  exact D.Phi_le_gen R W hV

/-- Field `U_le` of `LatticeFacts`. -/
theorem U_le : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W : Sub m, D.U R W ≤ W := by
  intro m R _ W
  exact D.U_le_gen R W

/-- Field `pot_U` of `LatticeFacts`. -/
theorem pot_U : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W : Sub m, pot D.ld R (D.U R W) = D.Phi R W := by
  intro m R _ W
  exact D.pot_U_gen R W

/-- Field `U_largest` of `LatticeFacts`. -/
theorem U_largest : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W V : Sub m, V ≤ W →
    pot D.ld R V = D.Phi R W → V ≤ D.U R W := by
  intro m R _ W V hV hP
  exact D.U_largest_gen R W hV hP

/-- Field `U_mono` of `LatticeFacts`. -/
theorem U_mono : ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ W' W : Sub m, W' ≤ W → D.U R W' ≤ D.U R W := by
  intro m R _ W' W h
  exact D.U_mono_gen R h

/-- Regression test: at `R = 1` the largest minimizer inside a coordinate subspace is the
subspace itself (the zero subspace is a minimizer there but not the largest). -/
theorem U_one_E {m : ℕ} (J : Finset (Fin m)) : D.U 1 (E J) = E J := by
  have hpot : ∀ V : Sub m, 0 ≤ pot D.ld 1 V := by
    intro V
    unfold pot
    rw [Real.log_one, mul_zero, sub_zero]
    exact D.ldet_nonneg V
  have hE : pot D.ld 1 (E J) = 0 := by
    simp [pot, HeightData.ld, D.coord]
  have hP : pot D.ld 1 (E J) = D.Phi 1 (E J) := by
    apply le_antisymm
    · have h := hpot (D.U 1 (E J))
      rw [hE]
      exact h
    · exact D.Phi_le_gen 1 (E J) le_rfl
  exact le_antisymm (D.U_le_gen 1 (E J)) (D.U_largest_gen 1 (E J) le_rfl hP)

/-- The regression test in ambient dimension zero. -/
theorem U_one_E_zero (J : Finset (Fin 0)) : D.U 1 (E J) = E J := D.U_one_E J

end Fields

end HeightData

end LocalCount.L4Plus
