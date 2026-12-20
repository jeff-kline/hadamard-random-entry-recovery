import LocalCount.Integration.SharedGram
import HadamardCount.LatticePoints.BinomialBound
import HadamardCount.LatticePoints.Gaussian.GramCovolume
import HadamardCount.LatticePoints.TranslateBall

/-!
# Track B, part 3: the ball estimate

`ball_estimate_aux : BallEstimate` follows from Blackthorn's `log_card_ball_le` applied to the real
span of the image of `G`, with centre and translate `0`, `A = 2`, `r = 2 √N`. Weak stability in
Gram form is the shared lemma with `a = log D`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj LocalCount.L4Plus
open scoped InnerProductSpace

noncomputable section

namespace LocalCount.Integration

theorem ball_estimate_aux : BallEstimate := by
  unfold BallEstimate
  intro m B G N h D hN hh hD hm P hPG hnorm hlow
  classical
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  have hlow' : Lower G B (Real.log D) := hlow
  obtain ⟨hGB, hXall⟩ := hlow
  obtain ⟨t0, ⟨b0, hb0li, hb0span, hb0Z, hb0det⟩, ht0⟩ := hXall B le_rfl
  have hZ : (↑(Submodule.span ℤ (Set.range b0)) : Set (Vec m)) = G :=
    hb0Z.trans (Set.inter_eq_left.mpr hGB)
  have hdimle : dim B ≤ m := by
    have h1 := Submodule.finrank_le B
    first
      | simpa [dim] using h1
      | (unfold dim; simpa using h1)
  have hvli : LinearIndependent ℝ (fun j => castE (1 : ℝ) (b0 j)) :=
    linIndep_real one_ne_zero hb0li
  obtain ⟨V, bV, hbV⟩ : ∃ (V : Submodule ℝ (Euc m)) (bV : Module.Basis (Fin (dim B)) ℝ V),
      ∀ j, (bV j : Euc m) = castE (1 : ℝ) (b0 j) :=
    ⟨_, Module.Basis.span hvli, fun j => by simp [Module.Basis.span_apply]⟩
  have hmap : Submodule.map (V.subtype.restrictScalars ℤ) (Submodule.span ℤ (Set.range bV)) =
      Submodule.span ℤ (Set.range fun j => castE (1 : ℝ) (b0 j)) := by
    rw [Submodule.map_span, ← Set.range_comp]
    have h1 : ((V.subtype.restrictScalars ℤ) ∘ bV) = fun j => castE (1 : ℝ) (b0 j) :=
      funext fun j => hbV j
    first
      | rw [h1]
      | exact congrArg (fun f => Submodule.span ℤ (Set.range f)) h1
  have hL1 : ∀ u : V, u ∈ Submodule.span ℤ (Set.range bV) →
      ∃ g ∈ G, (u : Euc m) = castE 1 g := by
    intro u hu
    have h1 : (u : Euc m) ∈ Submodule.span ℤ (Set.range fun j => castE (1 : ℝ) (b0 j)) := by
      rw [← hmap]
      exact Submodule.mem_map.mpr ⟨u, hu, rfl⟩
    obtain ⟨g, hg, hgu⟩ := exists_of_mem_castSpan b0 h1
    exact ⟨g, (Set.ext_iff.mp hZ g).mp hg, hgu⟩
  have hL2 : ∀ z ∈ G, ∃ y ∈ Submodule.span ℤ (Set.range bV), (y : Euc m) = castE 1 z := by
    intro z hz
    have hz' : z ∈ Submodule.span ℤ (Set.range b0) := (Set.ext_iff.mp hZ z).mpr hz
    have h1 := castE_mem_span (s := (1 : ℝ)) b0 hz'
    rw [← hmap] at h1
    obtain ⟨y, hy, hyz⟩ := Submodule.mem_map.mp h1
    exact ⟨y, hy, hyz⟩
  have hWS : HadamardCount.LatticePoints.WeaklyStableGram D (Submodule.span ℤ (Set.range bV)) := by
    refine ⟨hD0, fun k' u hu hpos => ?_⟩
    choose g hgG hgu using fun i => hL1 (u i) (hu i)
    have hgram : Matrix.gram ℝ u = Matrix.gram ℝ (fun i => castE (1 : ℝ) (g i)) := by
      ext a b'
      simp only [Matrix.gram_apply]
      rw [Submodule.coe_inner, hgu a, hgu b']
    rw [hgram] at hpos ⊢
    have hne := gd_ne_zero_of_gram_pos g hpos
    have hind := linIndep_of_gd_ne_zero hne
    have h1 := shared_gram hlow' g hind hgG
    rw [gram_castE_det, pow_two_mul_eq_exp hD0]
    simp only [one_pow, one_mul]
    exact h1
  have hGeom := ((HadamardCount.LatticePoints.weaklyStableGram_iff_covolumeLowerBound D
    (Submodule.span ℤ (Set.range bV))).mp hWS).2
  have hk : ((dim B : ℕ) : ℝ) ≤ h * N := by
    have h1 : ((dim B : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdimle
    linarith
  have hlog := HadamardCount.LatticePoints.log_card_ball_le V bV (0 : Euc m) (0 : Euc m) 2 N D h
    (2 * Real.sqrt N) hN.le hD hh hGeom hk le_rfl
  haveI : DiscreteTopology (Submodule.span ℤ (Set.range bV)) := inferInstance
  have hfin := (HadamardCount.LatticePoints.ambientTranslateBall_projection V
    (Submodule.span ℤ (Set.range bV)) (0 : Euc m) (0 : Euc m) (2 * Real.sqrt N)).1
  have hinj : Function.Injective (castE (m := m) 1) := castE_injective one_ne_zero
  have hmem : ∀ z ∈ P, castE (1 : ℝ) z ∈ HadamardCount.LatticePoints.ambientTranslateBall V
      (Submodule.span ℤ (Set.range bV)) (0 : Euc m) (0 : Euc m) (2 * Real.sqrt N) := by
    intro z hz
    have hzG : z ∈ G := hPG (Finset.mem_coe.mpr hz)
    obtain ⟨y, hyL, hyz⟩ := hL2 z hzG
    have hn : ‖castE (1 : ℝ) z‖ ≤ 2 * Real.sqrt N := by
      apply le_mul_sqrt_of_sq_le (by norm_num) (norm_nonneg _)
      rw [norm_castE_sq]
      have h1 := hnorm z hz
      nlinarith [h1]
    unfold HadamardCount.LatticePoints.ambientTranslateBall
    refine ⟨⟨y, hyL, ?_⟩, ?_⟩
    · show (0 : Euc m) + (y : Euc m) = castE 1 z
      rw [zero_add]
      exact hyz
    · rw [mem_closedBall_zero_iff]
      exact hn
  have hP_le := finset_card_le_ncard P (castE (1 : ℝ)) hinj _ hfin hmem
  have hcast : (P.card : ℝ) ≤ ((HadamardCount.LatticePoints.ambientTranslateBall V
      (Submodule.span ℤ (Set.range bV)) (0 : Euc m) (0 : Euc m) (2 * Real.sqrt N)).ncard : ℝ) := by
    exact_mod_cast hP_le
  have hconst : HadamardCount.LatticePoints.ballCountConstant 2 = LocalCount.Level.c1 := by
    unfold HadamardCount.LatticePoints.ballCountConstant LocalCount.Level.c1
    ring
  calc Real.log (max 1 (P.card : ℝ))
      ≤ Real.log (max 1 ((HadamardCount.LatticePoints.ambientTranslateBall V
          (Submodule.span ℤ (Set.range bV)) (0 : Euc m) (0 : Euc m) (2 * Real.sqrt N)).ncard : ℝ)) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl hcast)
    _ ≤ HadamardCount.LatticePoints.ballCountConstant 2 * (N / D ^ 2) * Real.log (3 * h * D ^ 2) :=
        hlog
    _ = LocalCount.Level.c1 * (N / D ^ 2) * Real.log (3 * h * D ^ 2) := by rw [hconst]

end LocalCount.Integration
