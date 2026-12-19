import LocalCount.L4Plus.Inputs
import LocalCount.L4Plus.ImageCard

/-!
# L4+ package C: the quotient count (Lemma 2.4) from the volume identity and the ball estimate

With `U = U_R(S)`, `B = S ∩ U^⊥` and `G = Q(U,S)`, minimality of `U` and the first volume identity
give `Lower G B (log R)`. The ball estimate with `D = R`, `N = r²`, `h = m / r²` then bounds the
number of classes modulo `U` of a finite set `F` whose pairwise differences lie in `S`.
-/

open LocalCount.Level LocalCount.L4Plus.Proj

noncomputable section
open Classical

namespace LocalCount.L4Plus

variable {m : ℕ}

theorem toVec_sub (y z : IVec m) : toVec (y - z) = toVec y - toVec z := by
  funext i
  simp [toVec]

/-- `Lower (Q(U,S)) (S ∩ U^⊥) (log R)` for the largest minimizer `U = U_R(S)`. -/
theorem lower_quot (D : HeightData) (hQ : QuotVol D) (R : ℝ) (S : Sub m) :
    Lower (Q (D.U R S) S) (S ⊓ orth (D.U R S)) (Real.log R) := by
  have hUS : D.U R S ≤ S := D.U_le_gen R S
  have hmin : ∀ {V : Sub m}, V ≤ S → D.Phi R S ≤ pot D.ld R V := fun hV => D.Phi_le_gen R S hV
  have hPU : pot D.ld R (D.U R S) = D.Phi R S := rfl
  generalize D.U R S = U at hUS hmin hPU ⊢
  refine ⟨?_, ?_⟩
  · rintro _ ⟨y, ⟨hyS, _⟩, rfl⟩
    refine Submodule.mem_inf.2 ⟨?_, coprojU_mem_orth U y⟩
    rw [coprojU_apply]
    exact S.sub_mem hyS (hUS (projU_mem U y))
  · intro X hX
    have hXS : X ≤ S := hX.trans inf_le_left
    have hXo : X ≤ orth U := hX.trans inf_le_right
    have hUV : U ≤ U ⊔ X := le_sup_left
    have hVS : U ⊔ X ≤ S := sup_le hUS hXS
    have hVX : (U ⊔ X) ⊓ orth U = X := by
      apply le_antisymm
      · intro v hv
        obtain ⟨hvV, hvo⟩ := Submodule.mem_inf.1 hv
        obtain ⟨u, hu, x, hx, rfl⟩ := Submodule.mem_sup.1 hvV
        have hu' : u ∈ orth U := by
          have h1 := (orth U).sub_mem hvo (hXo hx)
          simpa using h1
        have hu0 : u = 0 := eq_zero_of_mem_of_mem_orth hu hu'
        rw [hu0, zero_add]
        exact hx
      · exact le_inf le_sup_right hXo
    have hint : Q U S ∩ (X : Set (Vec m)) = Q U (U ⊔ X) ∩ (X : Set (Vec m)) := by
      ext w
      constructor
      · rintro ⟨⟨y, ⟨hyS, hz⟩, rfl⟩, hwX⟩
        refine ⟨⟨y, ⟨?_, hz⟩, rfl⟩, hwX⟩
        have e : projU U y + coprojU U y = y := by
          rw [coprojU_apply]
          abel
        rw [← e]
        exact Submodule.add_mem_sup (projU_mem U y) hwX
      · rintro ⟨⟨y, ⟨hyV, hz⟩, rfl⟩, hwX⟩
        exact ⟨⟨y, ⟨hVS hyV, hz⟩, rfl⟩, hwX⟩
    have hvol := hQ U (U ⊔ X) hUV
    rw [hVX] at hvol
    have hvol' : Vol (Q U S) X (D.ld (U ⊔ X) - D.ld U) := Vol.congr hint.symm hvol
    refine ⟨_, hvol', ?_⟩
    have h1 := hmin hVS
    have hd := dim_split hUV
    rw [hVX] at hd
    have hdR : ((dim (U ⊔ X) : ℕ) : ℝ) = (dim U : ℝ) + (dim X : ℝ) := by exact_mod_cast hd
    unfold pot at h1 hPU
    rw [hdR] at h1
    linarith

/-- **Lemma 2.4 (`quot_count`)**, in the type of the `LatticeFacts` field, from the inputs. -/
theorem quot_count (D : HeightData) (I : Inputs D) :
    ∀ {m : ℕ} (R : ℝ), 1 ≤ R → ∀ (S : Sub m) (F : Finset (IVec m)) (r : ℝ),
      1 ≤ r ^ 2 → r ^ 2 ≤ m → (∀ y ∈ F, (normSq y : ℝ) ≤ r ^ 2) →
      (∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ S) →
      (classesMod F (D.U R S) : ℝ) ≤
        Real.exp (c1 * (r ^ 2 / R ^ 2) * Real.log (3 * m * R ^ 2 / r ^ 2)) := by
  intro m R hR S F r hr1 hrm hnorm hpair
  rcases F.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · have h0 : classesMod (∅ : Finset (IVec m)) (D.U R S) = 0 := by simp [classesMod]
    rw [h0, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hL := lower_quot D I.quot_vol R S
    generalize D.U R S = U at hL ⊢
    obtain ⟨P, hP⟩ : ∃ P : Finset (Vec m),
        P = F.image fun y => coprojU U (toVec y - toVec y₀) := ⟨_, rfl⟩
    have hcard : classesMod F U = P.card := by
      rw [hP]
      exact classesMod_eq_card_coproj_sub F U y₀
    have hmem : ∀ z, z ∈ P ↔ ∃ y ∈ F, coprojU U (toVec y - toVec y₀) = z := by
      intro z
      rw [hP, Finset.mem_image]
    have hsub : (↑P : Set (Vec m)) ⊆ Q U S := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := (hmem w).1 (Finset.mem_coe.1 hw)
      exact ⟨toVec y - toVec y₀, ⟨hpair y hy y₀ hy₀, y - y₀, toVec_sub y y₀⟩, rfl⟩
    have hnormP : ∀ z ∈ P, ((dot z z : ℚ) : ℝ) ≤ 4 * r ^ 2 := by
      intro z hz
      obtain ⟨y, hy, rfl⟩ := (hmem z).1 hz
      have h1 := dot_coprojU_le U (toVec y - toVec y₀)
      have h2 : dot (toVec y - toVec y₀) (toVec y - toVec y₀) = (normSq (y - y₀) : ℚ) := by
        rw [← toVec_sub, ← normSq_eq_dot]
      have h3 : normSq (y - y₀) ≤ 2 * normSq y + 2 * normSq y₀ := by
        unfold normSq
        calc ∑ i, (y - y₀) i ^ 2 ≤ ∑ i, (2 * y i ^ 2 + 2 * y₀ i ^ 2) := by
              apply Finset.sum_le_sum
              intro i _
              simp only [Pi.sub_apply]
              nlinarith [sq_nonneg (y i + y₀ i)]
          _ = 2 * ∑ i, y i ^ 2 + 2 * ∑ i, y₀ i ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h4 : ((dot (coprojU U (toVec y - toVec y₀)) (coprojU U (toVec y - toVec y₀)) : ℚ) : ℝ)
          ≤ (normSq (y - y₀) : ℝ) := by
        have h5 : dot (coprojU U (toVec y - toVec y₀)) (coprojU U (toVec y - toVec y₀))
            ≤ (normSq (y - y₀) : ℚ) := by rw [← h2]; exact h1
        exact_mod_cast h5
      have h5 : (normSq (y - y₀) : ℝ) ≤ 2 * (normSq y : ℝ) + 2 * (normSq y₀ : ℝ) := by
        exact_mod_cast h3
      have h6 := hnorm y hy
      have h7 := hnorm y₀ hy₀
      linarith
    have hN : (0 : ℝ) < r ^ 2 := by linarith
    have hr0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr1
    have hr20 : r ^ 2 ≠ 0 := hN.ne'
    have hh : (1 : ℝ) ≤ (m : ℝ) / r ^ 2 := by
      rw [le_div_iff₀ hN]
      linarith
    have hhN : (m : ℝ) ≤ (m : ℝ) / r ^ 2 * r ^ 2 := le_of_eq (by field_simp)
    have hball := I.ball (S ⊓ orth U) (Q U S) (r ^ 2) ((m : ℝ) / r ^ 2) R hN hh hR hhN P hsub
      hnormP hL
    have hne : P.Nonempty :=
      ⟨coprojU U (toVec y₀ - toVec y₀), (hmem _).2 ⟨y₀, hy₀, rfl⟩⟩
    have hpos1 : 1 ≤ P.card := Nat.one_le_iff_ne_zero.2 hne.card_pos.ne'
    have hpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hne.card_pos
    have hmax : max 1 (P.card : ℝ) = P.card := max_eq_right (by exact_mod_cast hpos1)
    rw [hmax] at hball
    have e : 3 * (m : ℝ) * R ^ 2 / r ^ 2 = 3 * ((m : ℝ) / r ^ 2) * R ^ 2 := by ring
    rw [hcard, e]
    calc (P.card : ℝ) = Real.exp (Real.log (P.card : ℝ)) := (Real.exp_log hpos).symm
      _ ≤ _ := Real.exp_le_exp.2 hball

end LocalCount.L4Plus

#print axioms LocalCount.L4Plus.lower_quot
#print axioms LocalCount.L4Plus.quot_count
