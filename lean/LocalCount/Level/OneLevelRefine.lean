import LocalCount.Level.OneLevelDim

/-!
# Proposition 3.1, Hk bound: the subfamily refinement (round 16)

Paper section 3.4, "pass to a largest subfamily ... while `ℙ_μ(dim π_{U_J} V_ℓ > m^{4/5}) > 2ε`".

* `exists_good_J` : averaging; some `J` in the event keeps an `ε` fraction of the family cheap.
* `refine_one` : the loop for one position (strong induction on `dim V`).
* `refine_loop` : the loop over all positions.

All of this is abstract in the family (a finite set of "members" with a vector `xv` and a vector
`zv` with `zv ρ - zv ρ' = (xv ρ - xv ρ') / 2`).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts) {m : ℕ}

theorem exists_good_J {α : Type*} (W : Sub m) (μ : Law m) {R ε θ : ℝ} (hε0 : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (V : Sub m) (F : Finset α) (hne : F.Nonempty) (xv : α → IVec m)
    (hch : ∀ ρ ∈ F, 1 - ε ≤ μ.prob (fun J => Cheap L R (W ⊓ E J) (xv ρ)))
    (hB : 2 * ε < μ.prob (fun J => θ < (drop V (L.U R (W ⊓ E J)) : ℝ))) :
    ∃ J, θ < (drop V (L.U R (W ⊓ E J)) : ℝ) ∧
      ε * F.card ≤ ((F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).card : ℝ) := by
  by_contra hno
  push_neg at hno
  obtain ⟨cc, hcc⟩ : ∃ cc : Finset (Fin m) → ℝ, ∀ J, cc J =
      ((F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).card : ℝ) := ⟨_, fun _ => rfl⟩
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hdc : ∑ J, μ.w J * cc J =
      ∑ ρ ∈ F, μ.prob (fun J => Cheap L R (W ⊓ E J) (xv ρ)) := by
    calc ∑ J, μ.w J * cc J
        = ∑ J, ∑ ρ ∈ F, (if Cheap L R (W ⊓ E J) (xv ρ) then μ.w J else 0) := by
          apply Finset.sum_congr rfl
          intro J _
          rw [hcc J, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ρ _
          split_ifs <;> simp
      _ = ∑ ρ ∈ F, ∑ J, (if Cheap L R (W ⊓ E J) (xv ρ) then μ.w J else 0) := Finset.sum_comm
      _ = _ := rfl
  have hlow : (F.card : ℝ) * (1 - ε) ≤ ∑ J, μ.w J * cc J := by
    rw [hdc]
    calc (F.card : ℝ) * (1 - ε) = ∑ _ρ ∈ F, (1 - ε) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum (fun ρ hρ => hch ρ hρ)
  have hup : ∑ J, μ.w J * cc J ≤ (F.card : ℝ) - (1 - ε) * F.card *
      μ.prob (fun J => θ < (drop V (L.U R (W ⊓ E J)) : ℝ)) := by
    have hterm : ∀ J, μ.w J * cc J ≤ (F.card : ℝ) * μ.w J - (1 - ε) * F.card *
        (if θ < (drop V (L.U R (W ⊓ E J)) : ℝ) then μ.w J else 0) := by
      intro J
      have hw := μ.nonneg J
      have hcle : cc J ≤ F.card := by
        rw [hcc J]; exact_mod_cast Finset.card_filter_le _ _
      split_ifs with hbJ
      · have h1 := hno J hbJ
        rw [← hcc J] at h1
        nlinarith [mul_le_mul_of_nonneg_left h1.le hw]
      · nlinarith [mul_le_mul_of_nonneg_left hcle hw]
    calc ∑ J, μ.w J * cc J ≤ ∑ J, ((F.card : ℝ) * μ.w J - (1 - ε) * F.card *
          (if θ < (drop V (L.U R (W ⊓ E J)) : ℝ) then μ.w J else 0)) :=
          Finset.sum_le_sum (fun J _ => hterm J)
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, μ.sum_one, mul_one]
          rfl
  generalize hP : μ.prob (fun J => θ < (drop V (L.U R (W ⊓ E J)) : ℝ)) = P at hB hup
  have hkey := hlow.trans hup
  have h5 : ε < (1 - ε) * P := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - ε) (by linarith : (0 : ℝ) ≤ P)]
  nlinarith [mul_lt_mul_of_pos_right h5 hFpos]

theorem refine_one (W : Sub m) (μ : Law m) {R ε θ ν : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hθ : 0 ≤ θ)
    (hcat : ∀ J : Finset (Fin m), (classesMod ((box m m).filter fun x =>
        normSq x ≤ m ∧ CheapWith L.Phi L.U R (W ⊓ E J) x) (orth (L.U R (W ⊓ E J))) : ℝ) ≤
          Real.exp ν)
    {α : Type*} (xv : α → IVec m) (zv : α → Vec m)
    (hxz : ∀ ρ ρ', zv ρ - zv ρ' = (1 / 2 : ℚ) • (toVec (xv ρ) - toVec (xv ρ'))) :
    ∀ (d : ℕ) (V : Sub m) (F : Finset α), dim V = d →
      (∀ ρ ∈ F, ∀ ρ' ∈ F, zv ρ - zv ρ' ∈ V) →
      (∀ ρ ∈ F, xv ρ ∈ box m m ∧ normSq (xv ρ) ≤ m) →
      (∀ ρ ∈ F, 1 - ε ≤ μ.prob (fun J => Cheap L R (W ⊓ E J) (xv ρ))) → F.Nonempty →
      ∃ (F' : Finset α) (V' : Sub m) (n : ℕ), F' ⊆ F ∧ V' ≤ V ∧
        (∀ ρ ∈ F', ∀ ρ' ∈ F', zv ρ - zv ρ' ∈ V') ∧ (n : ℝ) * θ ≤ dim V ∧
        (F.card : ℝ) ≤ F'.card * Real.exp (n * (ν - Real.log ε)) ∧
        ¬ (2 * ε < μ.prob (fun J => θ < (drop V' (L.U R (W ⊓ E J)) : ℝ))) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro V F hd hinv hbox hch hne
    by_cases hB : 2 * ε < μ.prob (fun J => θ < (drop V (L.U R (W ⊓ E J)) : ℝ))
    · obtain ⟨J, hJB, hJc⟩ := exists_good_J L W μ hε0 hε2 V F hne xv hch hB
      have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
      have hF1pos : (0 : ℝ) < ((F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).card : ℝ) :=
        lt_of_lt_of_le (mul_pos hε0 hFpos) hJc
      have hne1 : (F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).Nonempty :=
        Finset.card_pos.1 (by exact_mod_cast hF1pos)
      let T : Finset (Vec m ⧸ orth (L.U R (W ⊓ E J))) :=
        ((box m m).filter fun x => normSq x ≤ m ∧ CheapWith L.Phi L.U R (W ⊓ E J) x).image
          (fun y => Submodule.mkQ (orth (L.U R (W ⊓ E J))) (toVec y))
      have hTcard : (T.card : ℝ) ≤ Real.exp ν := hcat J
      let g : α → Vec m ⧸ orth (L.U R (W ⊓ E J)) :=
        fun ρ => Submodule.mkQ (orth (L.U R (W ⊓ E J))) (toVec (xv ρ))
      have hmaps : ∀ ρ ∈ F.filter (fun ρ => Cheap L R (W ⊓ E J) (xv ρ)), g ρ ∈ T := by
        intro ρ hρ
        rw [Finset.mem_filter] at hρ
        exact Finset.mem_image.2 ⟨xv ρ, Finset.mem_filter.2 ⟨(hbox ρ hρ.1).1,
          (hbox ρ hρ.1).2, hρ.2⟩, rfl⟩
      obtain ⟨q, hqT, hq⟩ := exists_fiber (F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)) T g
        hmaps hne1
      let F2 := (F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).filter (fun ρ => g ρ = q)
      have hF2F : F2 ⊆ F := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
      have hq' : ((F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).card : ℝ) ≤
          Real.exp ν * F2.card := by
        have h1 : ((F.filter fun ρ => Cheap L R (W ⊓ E J) (xv ρ)).card : ℝ) ≤
            (T.card : ℝ) * F2.card := by exact_mod_cast hq
        exact h1.trans (mul_le_mul_of_nonneg_right hTcard (Nat.cast_nonneg _))
      have hF2pos : (0 : ℝ) < F2.card := by
        by_contra hnot
        have h0 : (F2.card : ℝ) = 0 := le_antisymm (not_lt.1 hnot) (Nat.cast_nonneg _)
        rw [h0, mul_zero] at hq'
        linarith
      have hne2 : F2.Nonempty := Finset.card_pos.1 (by exact_mod_cast hF2pos)
      have hinv2 : ∀ ρ ∈ F2, ∀ ρ' ∈ F2,
          zv ρ - zv ρ' ∈ V ⊓ orth (L.U R (W ⊓ E J)) := by
        intro ρ hρ ρ' hρ'
        have hρq : g ρ = q := (Finset.mem_filter.1 hρ).2
        have hρ'q : g ρ' = q := (Finset.mem_filter.1 hρ').2
        have h1 : g ρ = g ρ' := hρq.trans hρ'q.symm
        have h2 : toVec (xv ρ) - toVec (xv ρ') ∈ orth (L.U R (W ⊓ E J)) := by
          simp only [g, Submodule.mkQ_apply] at h1
          exact (Submodule.Quotient.eq _).1 h1
        refine Submodule.mem_inf.2 ⟨hinv ρ (hF2F hρ) ρ' (hF2F hρ'), ?_⟩
        rw [hxz]
        exact Submodule.smul_mem _ _ h2
      have hdp : 0 < drop V (L.U R (W ⊓ E J)) := by
        have h0 : (0 : ℝ) < drop V (L.U R (W ⊓ E J)) := lt_of_le_of_lt hθ hJB
        exact_mod_cast h0
      have hdd := drop_add_dim V (L.U R (W ⊓ E J))
      have hlt : dim (V ⊓ orth (L.U R (W ⊓ E J))) < d := by omega
      obtain ⟨F', V', n', hF'F2, hV'V2, hinv', hn', hcard', hend⟩ :=
        ih _ hlt (V ⊓ orth (L.U R (W ⊓ E J))) F2 rfl hinv2
          (fun ρ hρ => hbox ρ (hF2F hρ)) (fun ρ hρ => hch ρ (hF2F hρ)) hne2
      refine ⟨F', V', n' + 1, hF'F2.trans hF2F, hV'V2.trans inf_le_left, hinv', ?_, ?_, hend⟩
      · have h1' : (dim (V ⊓ orth (L.U R (W ⊓ E J))) : ℝ) +
            (drop V (L.U R (W ⊓ E J)) : ℝ) = dim V := by exact_mod_cast hdd
        push_cast
        nlinarith
      · have eΛ : Real.exp (((n' + 1 : ℕ) : ℝ) * (ν - Real.log ε)) =
            Real.exp ν * ε⁻¹ * Real.exp ((n' : ℝ) * (ν - Real.log ε)) := by
          have : (((n' + 1 : ℕ) : ℝ) * (ν - Real.log ε)) =
              ν + (-Real.log ε) + (n' : ℝ) * (ν - Real.log ε) := by push_cast; ring
          rw [this, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log hε0]
        rw [eΛ]
        have hexp0 : 0 ≤ Real.exp ν := (Real.exp_pos _).le
        have hεi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε0.le
        have s1 : (F.card : ℝ) ≤ Real.exp ν * F2.card * ε⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hε0]
          nlinarith
        have s2 : Real.exp ν * (F2.card : ℝ) * ε⁻¹ ≤
            Real.exp ν * (F'.card * Real.exp ((n' : ℝ) * (ν - Real.log ε))) * ε⁻¹ := by
          apply mul_le_mul_of_nonneg_right _ hεi
          exact mul_le_mul_of_nonneg_left hcard' hexp0
        calc (F.card : ℝ) ≤ Real.exp ν * F2.card * ε⁻¹ := s1
          _ ≤ _ := s2
          _ = _ := by ring
    · exact ⟨F, V, 0, Finset.Subset.refl _, le_rfl, hinv, by simp, by simp, hB⟩

theorem refine_loop (W : Sub m) (μ : Law m) {R ε θ ν M : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hθ : 0 < θ) (hν : 0 ≤ ν)
    (hcat : ∀ J : Finset (Fin m), (classesMod ((box m m).filter fun x =>
        normSq x ≤ m ∧ CheapWith L.Phi L.U R (W ⊓ E J) x) (orth (L.U R (W ⊓ E J))) : ℝ) ≤
          Real.exp ν)
    {α : Type*} {k : ℕ} (xv : Fin k → α → IVec m) (zv : Fin k → α → Vec m)
    (hxz : ∀ ℓ ρ ρ', zv ℓ ρ - zv ℓ ρ' = (1 / 2 : ℚ) • (toVec (xv ℓ ρ) - toVec (xv ℓ ρ')))
    (V0 : Fin k → Sub m) (hV0 : ∀ ℓ, (dim (V0 ℓ) : ℝ) ≤ M)
    (F0 : Finset α) (hne : F0.Nonempty)
    (hinv0 : ∀ ℓ, ∀ ρ ∈ F0, ∀ ρ' ∈ F0, zv ℓ ρ - zv ℓ ρ' ∈ V0 ℓ)
    (hpos : ∀ ℓ, V0 ℓ = ⊥ ∨ ∀ ρ ∈ F0, (xv ℓ ρ ∈ box m m ∧ normSq (xv ℓ ρ) ≤ m) ∧
      1 - ε ≤ μ.prob (fun J => Cheap L R (W ⊓ E J) (xv ℓ ρ))) :
    ∃ (F' : Finset α) (V' : Fin k → Sub m), F' ⊆ F0 ∧ F'.Nonempty ∧ (∀ ℓ, V' ℓ ≤ V0 ℓ) ∧
      (∀ ℓ, ∀ ρ ∈ F', ∀ ρ' ∈ F', zv ℓ ρ - zv ℓ ρ' ∈ V' ℓ) ∧
      (∀ ℓ, ¬ (2 * ε < μ.prob (fun J => θ < (drop (V' ℓ) (L.U R (W ⊓ E J)) : ℝ)))) ∧
      (F0.card : ℝ) ≤ F'.card * Real.exp (k * (M / θ * (ν - Real.log ε))) := by
  have hΛ : 0 ≤ ν - Real.log ε := by
    have : Real.log ε ≤ 0 := Real.log_nonpos hε0.le (by linarith)
    linarith
  have hclaim : ∀ s : Finset (Fin k), ∃ (F' : Finset α) (V' : Fin k → Sub m), F' ⊆ F0 ∧
      F'.Nonempty ∧ (∀ ℓ, V' ℓ ≤ V0 ℓ) ∧
      (∀ ℓ, ∀ ρ ∈ F', ∀ ρ' ∈ F', zv ℓ ρ - zv ℓ ρ' ∈ V' ℓ) ∧
      (∀ ℓ ∈ s, ¬ (2 * ε < μ.prob (fun J => θ < (drop (V' ℓ) (L.U R (W ⊓ E J)) : ℝ)))) ∧
      (∀ ℓ, ℓ ∉ s → V' ℓ = V0 ℓ) ∧
      (F0.card : ℝ) ≤ F'.card * Real.exp (s.card * (M / θ * (ν - Real.log ε))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨F0, V0, Finset.Subset.refl _, hne, fun _ => le_rfl, hinv0, by simp, fun _ _ => rfl,
        by simp⟩
    | insert ℓ0 s hℓ0 ih =>
      obtain ⟨F1, V1, hF1, hne1, hV1, hinv1, hend1, hsame1, hcard1⟩ := ih
      have hV1ℓ0 : V1 ℓ0 = V0 ℓ0 := hsame1 ℓ0 hℓ0
      -- the step for position ℓ0
      obtain ⟨F2, V2, n, hF2, hne2, hV2, hinv2, hn, hcard2, hend2⟩ :
          ∃ (F2 : Finset α) (V2 : Sub m) (n : ℕ), F2 ⊆ F1 ∧ F2.Nonempty ∧ V2 ≤ V1 ℓ0 ∧
            (∀ ρ ∈ F2, ∀ ρ' ∈ F2, zv ℓ0 ρ - zv ℓ0 ρ' ∈ V2) ∧ (n : ℝ) * θ ≤ M ∧
            (F1.card : ℝ) ≤ F2.card * Real.exp (M / θ * (ν - Real.log ε)) ∧
            ¬ (2 * ε < μ.prob (fun J => θ < (drop V2 (L.U R (W ⊓ E J)) : ℝ))) := by
        rcases hpos ℓ0 with hbot | hx
        · have hM0 : 0 ≤ M := (Nat.cast_nonneg (dim (V0 ℓ0))).trans (hV0 ℓ0)
          refine ⟨F1, V1 ℓ0, 0, Finset.Subset.refl _, hne1, le_rfl, hinv1 ℓ0, ?_, ?_, ?_⟩
          · simpa using hM0
          · have h3 : (0 : ℝ) ≤ M / θ * (ν - Real.log ε) := mul_nonneg (div_nonneg hM0 hθ.le) hΛ
            exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_exp h3)
          · have hnl : ¬ θ < 0 := not_lt.2 hθ.le
            have h0 : μ.prob (fun J => θ < (drop (⊥ : Sub m) (L.U R (W ⊓ E J)) : ℝ)) = 0 := by
              simp [Law.prob, drop_bot, hnl]
            rw [hV1ℓ0, hbot, h0]
            exact not_lt.2 (by linarith)
        · have hdimV : (dim (V1 ℓ0) : ℝ) ≤ M := by rw [hV1ℓ0]; exact hV0 ℓ0
          obtain ⟨F2, V2, n, hF2, hV2, hinv2, hn, hcard2, hend2⟩ :=
            refine_one L W μ hε0 hε2 hθ.le hcat (xv ℓ0) (zv ℓ0) (hxz ℓ0) _ (V1 ℓ0) F1 rfl
              (hinv1 ℓ0) (fun ρ hρ => (hx ρ (hF1 hρ)).1) (fun ρ hρ => (hx ρ (hF1 hρ)).2) hne1
          have hF1pos : (0 : ℝ) < F1.card := by exact_mod_cast hne1.card_pos
          have hF2pos : (0 : ℝ) < F2.card := by
            by_contra hnot
            have h0 : (F2.card : ℝ) = 0 := le_antisymm (not_lt.1 hnot) (Nat.cast_nonneg _)
            rw [h0, zero_mul] at hcard2
            linarith
          have hne2 : F2.Nonempty := Finset.card_pos.1 (by exact_mod_cast hF2pos)
          have hnM : (n : ℝ) ≤ M / θ := by
            rw [le_div_iff₀ hθ]; linarith
          refine ⟨F2, V2, n, hF2, hne2, hV2, hinv2, by linarith, ?_, hend2⟩
          refine hcard2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Nat.cast_nonneg _))
          exact mul_le_mul_of_nonneg_right hnM hΛ
      refine ⟨F2, fun ℓ => if ℓ = ℓ0 then V2 else V1 ℓ, hF2.trans hF1, hne2, ?_, ?_, ?_, ?_, ?_⟩
      · intro ℓ
        by_cases h : ℓ = ℓ0
        · simp only [h, if_true]
          exact hV2.trans (by rw [hV1ℓ0])
        · simp only [h, if_false]; exact hV1 ℓ
      · intro ℓ ρ hρ ρ' hρ'
        by_cases h : ℓ = ℓ0
        · simp only [h, if_true]; exact hinv2 ρ hρ ρ' hρ'
        · simp only [h, if_false]; exact hinv1 ℓ ρ (hF2 hρ) ρ' (hF2 hρ')
      · intro ℓ hℓ
        by_cases h : ℓ = ℓ0
        · simp only [h, if_true]; exact hend2
        · simp only [h, if_false]
          have : ℓ ∈ s := by
            rcases Finset.mem_insert.1 hℓ with h' | h'
            · exact absurd h' h
            · exact h'
          exact hend1 ℓ this
      · intro ℓ hℓ
        have h : ℓ ≠ ℓ0 := fun h' => hℓ (by rw [h']; exact Finset.mem_insert_self _ _)
        simp only [h, if_false]
        exact hsame1 ℓ (fun h' => hℓ (Finset.mem_insert_of_mem h'))
      · rw [Finset.card_insert_of_notMem hℓ0]
        have hexp : Real.exp (((s.card + 1 : ℕ) : ℝ) * (M / θ * (ν - Real.log ε))) =
            Real.exp (M / θ * (ν - Real.log ε)) *
              Real.exp ((s.card : ℝ) * (M / θ * (ν - Real.log ε))) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [hexp]
        calc (F0.card : ℝ) ≤ F1.card * Real.exp (s.card * (M / θ * (ν - Real.log ε))) := hcard1
          _ ≤ (F2.card * Real.exp (M / θ * (ν - Real.log ε))) *
                Real.exp (s.card * (M / θ * (ν - Real.log ε))) :=
              mul_le_mul_of_nonneg_right hcard2 (Real.exp_pos _).le
          _ = _ := by ring
  obtain ⟨F', V', h1, h2, h3, h4, h5, -, h7⟩ := hclaim Finset.univ
  exact ⟨F', V', h1, h2, h3, h4, fun ℓ => h5 ℓ (Finset.mem_univ ℓ), by simpa using h7⟩

end LocalCount.Level
