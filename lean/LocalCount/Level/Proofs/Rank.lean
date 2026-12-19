import LocalCount.Level.Defs

/-!
# Lemma 2.9 (rank under coordinate extension): proof from the `LatticeFacts` fields

Steps 1-6 of the plan.  Also provides the coordinate-subspace dimension facts used in the proof of
Lemma 2.10.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Proofs

lemma mem_E_iff {m : ℕ} {J : Finset (Fin m)} {v : Vec m} : v ∈ E J ↔ ∀ i, i ∉ J → v i = 0 := by
  simp [E, Submodule.mem_iInf]

lemma dim_mono {m : ℕ} {A B : Sub m} (h : A ≤ B) : dim A ≤ dim B :=
  Submodule.finrank_mono h

/-- A subspace of `E_J` has dimension at most `|J|`. -/
lemma dim_le_card_of_le_E {m : ℕ} {A : Sub m} {J : Finset (Fin m)} (h : A ≤ E J) :
    dim A ≤ J.card := by
  let f : Vec m →ₗ[ℚ] (J → ℚ) := LinearMap.pi (fun i => LinearMap.proj (i : Fin m))
  have hinj : Function.Injective (f.domRestrict A) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ J
    · have := congrFun hx ⟨i, hi⟩
      simpa [f] using this
    · simpa using mem_E_iff.mp (h x.2) i hi
  calc dim A = Module.finrank ℚ A := rfl
    _ ≤ Module.finrank ℚ (J → ℚ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = J.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- Step 5: `dim A ≤ dim (A ∩ E_J) + |K \ J|` for `A ≤ E_K`. -/
lemma dim_le_dim_inf_E_add {m : ℕ} (A : Sub m) {J K : Finset (Fin m)} (hAK : A ≤ E K) :
    dim A ≤ dim (A ⊓ E J) + (K \ J).card := by
  let f : Vec m →ₗ[ℚ] ((K \ J : Finset (Fin m)) → ℚ) :=
    LinearMap.pi (fun i => LinearMap.proj (i : Fin m))
  have h1 := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  have h2 : Module.finrank ℚ (LinearMap.range (f.domRestrict A)) ≤ (K \ J).card := by
    calc _ ≤ Module.finrank ℚ ((K \ J : Finset (Fin m)) → ℚ) := Submodule.finrank_le _
      _ = (K \ J).card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have h3 : Module.finrank ℚ (LinearMap.ker (f.domRestrict A)) ≤ dim (A ⊓ E J) := by
    have hle : (LinearMap.ker (f.domRestrict A)).map A.subtype ≤ A ⊓ E J := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : f (x : Vec m) = 0 := LinearMap.mem_ker.mp hx
      rw [Submodule.mem_inf]
      refine ⟨x.2, ?_⟩
      rw [mem_E_iff]
      intro i hi
      by_cases hiK : i ∈ K
      · have := congrFun hx' ⟨i, Finset.mem_sdiff.mpr ⟨hiK, hi⟩⟩
        simpa [f] using this
      · simpa using mem_E_iff.mp (hAK x.2) i hiK
    calc Module.finrank ℚ (LinearMap.ker (f.domRestrict A))
        = Module.finrank ℚ ((LinearMap.ker (f.domRestrict A)).map A.subtype) :=
          (Submodule.finrank_map_subtype_eq A _).symm
      _ ≤ dim (A ⊓ E J) := Submodule.finrank_mono hle
  have h4 : Module.finrank ℚ A = dim A := rfl
  omega

lemma one_le_sqrt_of_one_lt {R : ℝ} (hR : 1 < R) : 1 ≤ Real.sqrt R := by
  have h0 := Real.sqrt_nonneg R
  have h1 := Real.sq_sqrt (show 0 ≤ R by linarith)
  by_contra h
  push_neg at h
  nlinarith

/-- **Lemma 2.9**, from the lattice-fact fields. -/
theorem rank_coord_ext_aux (L : LatticeFacts) {m : ℕ} {R : ℝ} (hR : 1 < R) (V : Sub m)
    {J K : Finset (Fin m)} (hJK : J ⊆ K) {w d₀ : ℕ} (hw : (K \ J).card ≤ w)
    (hd : dim (L.U R (V ⊓ E J)) ≤ d₀) :
    dim (L.U (Real.sqrt R) (V ⊓ E K)) ≤ 2 * (w + d₀) := by
  have hs : 1 ≤ Real.sqrt R := one_le_sqrt_of_one_lt hR
  have hlogs : Real.log (Real.sqrt R) = Real.log R / 2 := Real.log_sqrt (by linarith)
  have hℓ : 0 < Real.log R := Real.log_pos hR
  obtain ⟨U', hU'⟩ : ∃ U' : Sub m, U' = L.U (Real.sqrt R) (V ⊓ E K) := ⟨_, rfl⟩
  rw [← hU']
  have hU'W : U' ≤ V ⊓ E K := by rw [hU']; exact L.U_le _ hs _
  -- step 1
  have h1 : L.ldet U' ≤ (dim U' : ℝ) * (Real.log R / 2) := by
    have ha := L.Phi_le (Real.sqrt R) hs (V ⊓ E K) (⊥ : Sub m) bot_le
    have hb := L.pot_U (Real.sqrt R) hs (V ⊓ E K)
    rw [← hU'] at hb
    have hdb : dim (⊥ : Sub m) = 0 := by simp [dim]
    unfold pot at ha hb
    rw [L.ldet_bot, hdb] at ha
    rw [hlogs] at ha hb
    simp only [Nat.cast_zero, zero_mul, sub_zero] at ha
    linarith
  -- step 2
  have h2 : L.ldet (U' ⊓ E J) ≤ L.ldet U' := L.ldet_coord U' J
  -- step 3
  have hIle : U' ⊓ E J ≤ V ⊓ E J :=
    le_inf (inf_le_left.trans (hU'W.trans inf_le_left)) inf_le_right
  have h3 := L.Phi_le R hR.le (V ⊓ E J) (U' ⊓ E J) hIle
  unfold pot at h3
  -- step 4
  have h4 := L.pot_U R hR.le (V ⊓ E J)
  unfold pot at h4
  have hdd : (dim (L.U R (V ⊓ E J)) : ℝ) ≤ d₀ := by exact_mod_cast hd
  have h4' : -(d₀ : ℝ) * Real.log R ≤ L.Phi R (V ⊓ E J) := by
    have := L.ldet_nonneg (L.U R (V ⊓ E J))
    nlinarith [mul_nonneg (sub_nonneg.mpr hdd) hℓ.le]
  -- step 5
  have hU'E : U' ≤ E K := hU'W.trans inf_le_right
  have h5 := dim_le_dim_inf_E_add U' (J := J) hU'E
  have h5' : (dim U' : ℝ) ≤ (dim (U' ⊓ E J) : ℝ) + w := by
    have : dim U' ≤ dim (U' ⊓ E J) + w := by omega
    exact_mod_cast this
  -- step 6
  have h6 : ((dim (U' ⊓ E J) : ℝ) - d₀) * Real.log R ≤ ((dim U' : ℝ) / 2) * Real.log R := by
    nlinarith
  have h7 : (dim (U' ⊓ E J) : ℝ) - d₀ ≤ (dim U' : ℝ) / 2 := le_of_mul_le_mul_right h6 hℓ
  have h8 : (dim U' : ℝ) ≤ 2 * (w + d₀) := by linarith
  exact_mod_cast h8

end Proofs
end LocalCount.Level
