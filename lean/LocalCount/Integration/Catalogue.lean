import LocalCount.Integration.SharedGram
import LocalCount.L4Plus.DualInputs
import HadamardCount.Counting.SingleScale.StableBallCount
import HadamardCount.Counting.Multiscale.MultiscaleStages
import Submission.Uncrossing

/-!
# Track B, part 4: the catalogue estimate

`catalogue_estimate_aux : D2.CatalogueEstimate`. Let `A` be `R` times the real image of `G`. Stability
of `A` (every discrete sublattice has determinant at least `1`) is the shared lemma with
`a = -log R`; the sublattice attached to each witness subspace has rank below `k` and covolume at most
`exp w`; the count is Blackthorn's `small_sublattice_vectors_ncard_le_of_short_vectors`, whose bound is
`dualBound`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj LocalCount.L4Plus
open scoped InnerProductSpace

noncomputable section

namespace LocalCount.Integration

variable {m : ℕ}

/-- The determinant of the scaled image of a basis with log covolume `t`. -/
theorem det_castSpan_le {R w t : ℝ} (hR : 0 < R) {d : ℕ} (c : Fin d → Vec m)
    (hcli : LinearIndependent ℚ c) (hdet : ((gd c : ℚ) : ℝ) = Real.exp (2 * t))
    (hwt : t + d * Real.log R ≤ w)
    [DiscreteTopology (Submodule.span ℤ (Set.range fun j => castE R (c j)))] :
    ReverseMinkowski.determinant (Submodule.span ℤ (Set.range fun j => castE R (c j))) ≤
      Real.exp w := by
  have hwcli := linIndep_real hR.ne' hcli
  have hZ := LinearIndependent.restrict_scalars' ℤ hwcli
  let β := Module.Basis.span hZ
  rw [Submission.Uncrossing.det_eq_sqrt_gram_any_basis β]
  have hfam' : ∀ j, ((β j : Euc m) = castE R (c j)) := fun j => by
    simp [β, Module.Basis.span_apply]
  have hfam : (fun j => ((β j : Euc m))) = fun j => castE R (c j) := funext hfam'
  rw [hfam, gram_castE_det, hdet, sq_pow_eq hR d, ← Real.exp_add]
  have hle : Real.exp (2 * d * Real.log R + 2 * t) ≤ (Real.exp w) ^ 2 := by
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [hwt]
  calc Real.sqrt (Real.exp (2 * d * Real.log R + 2 * t)) ≤ Real.sqrt ((Real.exp w) ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = Real.exp w := Real.sqrt_sq (Real.exp_pos w).le

theorem catalogue_estimate_aux : D2.CatalogueEstimate := by
  unfold D2.CatalogueEstimate
  intro m _hm R hR k _hk w _hw B G hlow P hP hwit
  classical
  have hR0 : 0 < R := by linarith
  have hlow' : Lower G B (-Real.log R) := hlow
  obtain ⟨hGB, hXall⟩ := hlow'
  have hlow'' : Lower G B (-Real.log R) := hlow
  obtain ⟨t0, ⟨b0, hb0li, hb0span, hb0Z, hb0det⟩, ht0⟩ := hXall B le_rfl
  have hZ : (↑(Submodule.span ℤ (Set.range b0)) : Set (Vec m)) = G :=
    hb0Z.trans (Set.inter_eq_left.mpr hGB)
  have hdimle : dim B ≤ m := by
    have h1 := Submodule.finrank_le B
    first
      | simpa [dim] using h1
      | (unfold dim; simpa using h1)
  have hw0li : LinearIndependent ℝ (fun j => castE R (b0 j)) := linIndep_real hR0.ne' hb0li
  obtain ⟨A, hAdef⟩ : ∃ A : Submodule ℤ (Euc m),
      A = Submodule.span ℤ (Set.range fun j => castE R (b0 j)) := ⟨_, rfl⟩
  haveI hAdisc : DiscreteTopology A := by
    rw [hAdef]
    exact discrete_span_of_linIndep hw0li
  have hmemA : ∀ x ∈ A, ∃ g ∈ G, x = castE R g := by
    intro x hx
    rw [hAdef] at hx
    obtain ⟨z, hz, hxz⟩ := exists_of_mem_castSpan b0 hx
    exact ⟨z, (Set.ext_iff.mp hZ z).mp hz, hxz⟩
  have hcastA : ∀ g ∈ G, castE R g ∈ A := by
    intro g hg
    rw [hAdef]
    exact castE_mem_span b0 ((Set.ext_iff.mp hZ g).mpr hg)
  have hrank : Module.finrank ℤ A ≤ m := by
    rw [hAdef, finrank_span_zint hw0li]
    exact hdimle
  have hstab : ∀ A' (_hA' : A' ≤ A) [DiscreteTopology A'],
      ReverseMinkowski.determinant A' ≥ 1 := by
    intro A' hA' _
    have hpos0 := Submission.Uncrossing.det_pos (L := A')
    let β := Module.finBasis ℤ A'
    rw [Submission.Uncrossing.det_eq_sqrt_gram_any_basis β] at hpos0 ⊢
    have hpos : 0 < (Matrix.gram ℝ fun j => ((β j : A') : Euc m)).det := Real.sqrt_pos.mp hpos0
    have hge := gram_lower_of_mem hR0 hlow'' (fun j => ((β j : A') : Euc m))
      (fun j => hmemA _ (hA' (β j).2)) hpos
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt hge
  have hshort : ∀ (M : Submodule ℤ (Euc m)) [DiscreteTopology M], M ≤ A →
      0 < Module.finrank ℤ M → Module.finrank ℤ M < k →
      ReverseMinkowski.determinant M ≤ Real.exp w →
      ∃ u : Fin (Module.finrank ℤ M) → Euc m,
        (∀ j, u j ∈ M) ∧ LinearIndependent ℝ u ∧
          ∀ j, ‖u j‖ ≤ 33 * Real.exp w * Real.sqrt (k : ℝ) := by
    intro M _ hMA hpos hlt hdet
    exact HadamardCount.Multiscale.exists_catalogue_span_vectors A hstab M hMA hpos hlt hdet
  have hmemF : ∀ z ∈ P, castE R z ∈ HadamardCount.SingleScale.shortSublatticeVectors A k w
      (R * Real.sqrt (m : ℝ)) := by
    intro z hz
    obtain ⟨hzG, hzdot⟩ := hP z hz
    obtain ⟨X, hXB, t, hzX, hdimX, ⟨c, hcli, hcspan, hcZ, hcdet⟩, hwt⟩ := hwit z hz
    have hcG : ∀ j, c j ∈ G := by
      intro j
      have h1 : c j ∈ G ∩ (X : Set (Vec m)) := by
        rw [← hcZ]
        exact Submodule.subset_span ⟨j, rfl⟩
      exact h1.1
    have hzc : z ∈ Submodule.span ℤ (Set.range c) := by
      have h1 : z ∈ G ∩ (X : Set (Vec m)) := ⟨hzG, hzX⟩
      rw [← hcZ] at h1
      exact h1
    have hwcli : LinearIndependent ℝ (fun j => castE R (c j)) := linIndep_real hR0.ne' hcli
    haveI hMdisc : DiscreteTopology (Submodule.span ℤ (Set.range fun j => castE R (c j))) :=
      discrete_span_of_linIndep hwcli
    have hMA : Submodule.span ℤ (Set.range fun j => castE R (c j)) ≤ A := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hcastA (c j) (hcG j)
    have hfM : castE R z ∈ Submodule.span ℤ (Set.range fun j => castE R (c j)) :=
      castE_mem_span c hzc
    have hrk : Module.finrank ℤ (Submodule.span ℤ (Set.range fun j => castE R (c j))) < k := by
      rw [finrank_span_zint hwcli]
      exact hdimX
    have hdet : ReverseMinkowski.determinant
        (Submodule.span ℤ (Set.range fun j => castE R (c j))) ≤ Real.exp w :=
      det_castSpan_le hR0 c hcli hcdet hwt
    have hnorm : ‖castE R z‖ ≤ R * Real.sqrt (m : ℝ) := by
      apply le_mul_sqrt_of_sq_le hR0.le (norm_nonneg _)
      rw [norm_castE_sq]
      have h1 : ((dot z z : ℚ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzdot
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg R)
    unfold HadamardCount.SingleScale.shortSublatticeVectors
    first
      | exact ⟨hcastA z hzG, hnorm, _, hMA, hfM, hrk, hdet⟩
      | (rw [Set.mem_setOf_eq]; exact ⟨hcastA z hzG, hnorm, _, hMA, hfM, hrk, hdet⟩)
      | (simp only [Set.mem_setOf_eq]; exact ⟨hcastA z hzG, hnorm, _, hMA, hfM, hrk, hdet⟩)
  have hinj : Function.Injective (castE (m := m) R) := castE_injective hR0.ne'
  obtain ⟨hfin, hcard⟩ := HadamardCount.SingleScale.small_sublattice_vectors_ncard_le_of_short_vectors
    (R_row := R * Real.sqrt (m : ℝ)) A hrank hstab hshort
  have hPle : P.card ≤ (HadamardCount.SingleScale.shortSublatticeVectors A k w
      (R * Real.sqrt (m : ℝ))).ncard :=
    finset_card_le_ncard P (castE R) hinj _ hfin hmemF
  calc (P.card : ℝ) ≤ ((HadamardCount.SingleScale.shortSublatticeVectors A k w
        (R * Real.sqrt (m : ℝ))).ncard : ℝ) := by exact_mod_cast hPle
    _ ≤ dualBound m k w R := hcard

end LocalCount.Integration
