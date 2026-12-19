import LocalCount.L4Plus.DualInputs
import LocalCount.L4Plus.ImageCard

/-!
# L4+ package D2, part 2: `cheap_classes` from the dual inputs

Derives the `cheap_classes` field of `LatticeFacts` (with `m0 = 3`, `Cnu = 10^7`) from the dual
volume identity, the catalogue estimate and the package A, B, D1 results.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section
open Classical

namespace LocalCount.L4Plus.D2

variable {m : ℕ}

theorem lower_dual (D : HeightData) (hd : DualVolIdentity D) (R : ℝ) (hR : 1 ≤ R) (W : Sub m) :
    Lower (Adual (D.U R W)) (D.U R W) (-Real.log R) := by
  refine ⟨fun z hz => hz.1, ?_⟩
  intro X hX
  have hT : (D.U R W ⊓ orth X) ≤ D.U R W := inf_le_left
  have hv := hd (D.U R W ⊓ orth X) (D.U R W) hT
  rw [inf_orth_inf_orth hX] at hv
  refine ⟨_, hv, ?_⟩
  have hTW : (D.U R W ⊓ orth X) ≤ W := hT.trans (D.U_le R hR W)
  have hmin := D.Phi_le R hR W _ hTW
  have hU := D.pot_U R hR W
  unfold pot at hmin hU
  have hdim := dim_split hT
  rw [inf_orth_inf_orth hX] at hdim
  have hdimR : (dim (D.U R W) : ℝ) = dim (D.U R W ⊓ orth X) + dim X := by exact_mod_cast hdim
  have h1 : (dim (D.U R W) : ℝ) * Real.log R
      = dim (D.U R W ⊓ orth X) * Real.log R + dim X * Real.log R := by rw [hdimR]; ring
  linarith

theorem proj_mem_dual (U : Sub m) (y : IVec m) : projU U (toVec y) ∈ Adual U := by
  refine ⟨projU_mem U _, ?_⟩
  intro b hb
  obtain ⟨hbU, hbi⟩ := hb
  choose nn hnn using hbi
  refine ⟨∑ i, y i * nn i, ?_⟩
  rw [projU_dot U _ _ hbU]
  simp only [dot, toVec, hnn]
  push_cast
  rfl

theorem cheap_classes_bound (D : HeightData) (hd : DualVolIdentity D) (hc : CatalogueEstimate)
    {m : ℕ} (hm : 3 ≤ m) (R : ℝ) (hR2 : 2 ≤ R) (hR : R ≤ 2 * Real.log (3 * m) ^ 2) (W : Sub m) :
    (classesMod ((box m m).filter fun x => normSq x ≤ m ∧ CheapWith D.Phi D.U R W x)
        (orth (D.U R W)) : ℝ) ≤
      Real.exp ((10000000 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) := by
  have hR1 : 1 ≤ R := by linarith
  set F := (box m m).filter fun x => normSq x ≤ m ∧ CheapWith D.Phi D.U R W x with hF
  set U := D.U R W with hUdef
  set k : ℕ := ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ with hk
  set w : ℝ := Real.log m / 10 with hw
  rw [classesMod_orth_eq_card_proj]
  set P := F.image fun y => projU U (toVec y) with hP
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hk1 : 1 ≤ k := by
    rw [hk]
    apply Nat.le_floor
    simp only [Nat.cast_one]
    exact Real.one_le_rpow hm1 (by norm_num)
  have hw0 : 0 ≤ w := by
    rw [hw]
    have := Real.log_nonneg hm1
    linarith
  have hlow := lower_dual D hd R hR1 W
  have hPle : (P.card : ℝ) ≤ dualBound m k w R := by
    apply hc m hm R (by linarith) k hk1 w hw0 U (Adual U) hlow P
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      refine ⟨proj_mem_dual U y, ?_⟩
      have hyF := (Finset.mem_filter.1 hy).2
      have h1 := dot_projU_le U (toVec y)
      have h2 := normSq_eq_dot y
      have h3 : (normSq y : ℚ) ≤ (m : ℚ) := by exact_mod_cast hyF.1
      linarith
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨_, hyc⟩ := (Finset.mem_filter.1 hy).2
      obtain ⟨hpot, hdimlt⟩ := hyc
      set T := D.U R (W ⊓ perp y) with hT
      have hTU : T ≤ U := D.U_mono R hR1 _ _ inf_le_left
      refine ⟨U ⊓ orth T, inf_le_left, D.ld T - D.ld U, ?_, ?_, hd T U hTU, ?_⟩
      · refine Submodule.mem_inf.2 ⟨projU_mem U _, ?_⟩
        rw [mem_orth]
        intro t ht
        have htU : t ∈ U := hTU ht
        have htp : t ∈ perp y := (D.U_le R hR1 _ ht).2
        rw [dot_comm, projU_dot U _ _ htU, dot_comm]
        have : dotLin (toVec y) t = 0 := htp
        rwa [dotLin_apply] at this
      · have hdim := dim_split hTU
        have hdimR : (dim U : ℝ) = dim T + dim (U ⊓ orth T) := by exact_mod_cast hdim
        have : ((dim (U ⊓ orth T) : ℕ) : ℝ) < k := by linarith
        exact_mod_cast this
      · have hdim := dim_split hTU
        have hdimR : (dim U : ℝ) = dim T + dim (U ⊓ orth T) := by exact_mod_cast hdim
        have hp1 := D.pot_U R hR1 (W ⊓ perp y)
        have hp2 := D.pot_U R hR1 W
        unfold pot at hp1 hp2
        have h1 : (dim U : ℝ) * Real.log R
            = dim T * Real.log R + dim (U ⊓ orth T) * Real.log R := by rw [hdimR]; ring
        have e1 : D.Phi R (W ⊓ perp y) = D.ld T - dim T * Real.log R := by rw [← hp1]
        have e2 : D.Phi R W = D.ld U - dim U * Real.log R := by rw [← hp2]
        rw [e1, e2] at hpot
        rw [hw]
        linarith
  have hlog := log_dualBound_le m hm R hR2 hR
  rcases Nat.eq_zero_or_pos P.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero]; exact (Real.exp_pos _).le
  · have hdpos : 0 < dualBound m k w R :=
      lt_of_lt_of_le (by exact_mod_cast hpos) hPle
    calc (P.card : ℝ) ≤ dualBound m k w R := hPle
      _ = Real.exp (Real.log (dualBound m k w R)) := (Real.exp_log hdpos).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog

/-- The `cheap_classes` field type, as it appears in `LatticeFacts` with `m0 = 3`, `Cnu = 10^7`. -/
theorem cheap_classes (D : HeightData) (hd : DualVolIdentity D) (hc : CatalogueEstimate) :
    ∀ {m : ℕ}, 3 ≤ m → ∀ (R : ℝ), 2 ≤ R → R ≤ 2 * Real.log (3 * m) ^ 2 →
    ∀ W : Sub m,
      (classesMod ((box m m).filter fun x => normSq x ≤ m ∧ CheapWith D.Phi D.U R W x)
          (orth (D.U R W)) : ℝ) ≤
        Real.exp ((10000000 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4) :=
  fun {_} hm R hR2 hR W => cheap_classes_bound D hd hc hm R hR2 hR W

end LocalCount.L4Plus.D2

#print axioms LocalCount.L4Plus.D2.lower_dual
#print axioms LocalCount.L4Plus.D2.proj_mem_dual
#print axioms LocalCount.L4Plus.D2.cheap_classes_bound
#print axioms LocalCount.L4Plus.D2.cheap_classes
