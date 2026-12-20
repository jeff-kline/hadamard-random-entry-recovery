import LocalCount.Level.Defs
import LocalCount.Level.TypeDist
import LocalCount.Level.Proofs.Minimax

/-!
# Copy of Lemma 3.3 (`law_exists`) for the Proposition 3.1 chain

`law_exists_c` has the statement and proof of the pinned `law_exists` (in `Level/Statements.lean`);
it exists so the one-level chain does not import `Level/Statements.lean`, which will import it.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

theorem law_exists_c {m t : ℕ} (P : RowProblem m t) (S : Finset (Fin t))
    (C : Fin t → Finset (IVec m)) (k : ℕ) (C₃ : ℝ) (hk : 1 ≤ k) :
    let w : ℝ := k * P.u
    let a : ℝ := Real.log (Real.exp 1 * m / w)
    let R : ℝ := 2 * a ^ 2
    let β : ℝ := a ^ (-(3 : ℝ))
    let d₀ : ℝ := k * (m : ℝ) ^ ((4 : ℝ) / 5)
    let c : ℕ := ⌊Real.exp (a / 2)⌋₊
    let Θ : ℝ := (1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
      (C₃ + 1) * a ^ (-(1 : ℝ) / 3)
    (∀ ν : TypeDist (Zset P S C) k P.u,
        (∀ J : Finset (Fin m), (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4) →
          (∑ τ ∈ ν.supp, if τ.Good L R β d₀ J then 0 else ν.wt τ) ≤ β) →
        (∑ τ ∈ ν.supp, ν.wt τ * τ.rate) ≤
          (1 + C₃ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) + C₃ * a ^ (-(1 : ℝ) / 3)) →
    ∃ μ : Law m, (∀ J, μ.w J ≠ 0 → (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4)) ∧
      ∀ τ : TypeT (Zset P S C) k P.u, Θ < τ.rate →
        β < μ.prob fun J => ¬ τ.Good L R β d₀ J := by
  intro w a R β d₀ c Θ hent
  have hperm0 : (∅ : Finset (Fin m)).card ≤ 0 := by simp
  by_cases ha : a < 0
  · have key : ∀ x : ℝ, x < 0 → x ^ (-(3 : ℝ)) < 0 := by
      intro x hx
      have h3 : x ^ 3 < 0 := by
        have e : x ^ 3 = x * (x * x) := by ring
        rw [e]
        exact mul_neg_of_neg_of_pos hx (mul_self_pos.mpr hx.ne)
      have e2 : x ^ (-(3 : ℝ)) = (x ^ 3)⁻¹ := by
        have e3 : (-(3 : ℝ)) = (((-3 : ℤ)) : ℝ) := by norm_num
        rw [e3, Real.rpow_intCast]
        first | simp [zpow_neg] | (rw [zpow_neg]; norm_cast)
      rw [e2]
      exact inv_lt_zero.mpr h3
    have hβ : β < 0 := key a ha
    let μ0 : Law m := ⟨fun J => if J = ∅ then 1 else 0,
      fun J => by by_cases h : J = ∅ <;> simp [h], by simp [Finset.sum_ite_eq']⟩
    refine ⟨μ0, ?_, ?_⟩
    · intro J hJ
      have : J = ∅ := by by_contra h; exact hJ (by simp [μ0, h])
      subst this
      simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · intro τ _
      refine lt_of_lt_of_le hβ ?_
      exact Finset.sum_nonneg (fun J _ => by
        split_ifs
        · exact μ0.nonneg J
        · exact le_rfl)
  · push_neg at ha
    -- finiteness of the type of types
    have hfin : Finite (TypeT (Zset P S C) k P.u) :=
      Finite.of_injective
        (fun τ : TypeT (Zset P S C) k P.u =>
          (⟨τ.reps, Finset.mem_powerset.mpr τ.sub⟩ :
            ↥((Level.reps (Zset P S C) k P.u).powerset)))
        (by
          intro τ1 τ2 h
          cases τ1; cases τ2
          simp only [Subtype.mk.injEq] at h
          subst h; rfl)
    let ι := {τ : TypeT (Zset P S C) k P.u // Θ < τ.rate}
    let κ := {J : Finset (Fin m) // (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4)}
    haveI : Finite ι := Subtype.finite
    haveI : Fintype ι := Fintype.ofFinite ι
    haveI : Fintype κ := Subtype.fintype _
    have hwnn : 0 ≤ 3 * (c : ℝ) * w * Real.exp (a / 4) := by positivity
    haveI : Nonempty κ := ⟨⟨∅, by simpa using hwnn⟩⟩
    have hlt : ∀ ν ∈ stdSimplex ℝ ι, ∃ j : κ,
        β < ∑ i : ι, if ¬ i.1.Good L R β d₀ j.1 then ν i else 0 := by
      intro ν hν
      by_contra hcon
      push_neg at hcon
      let ν' : TypeDist (Zset P S C) k P.u :=
        { supp := (Finset.univ : Finset ι).image Subtype.val
          wt := fun τ => if h : Θ < τ.rate then ν ⟨τ, h⟩ else 0
          nonneg := fun τ => by
            by_cases h : Θ < τ.rate
            · simp only [h, dif_pos]; exact hν.1 _
            · simp [h]
          sum_one := by
            rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
            have : ∀ i : ι, (if h : Θ < i.1.rate then ν ⟨i.1, h⟩ else 0) = ν i := by
              intro i; simp [i.2]
            simp only [this]
            exact hν.2 }
      have hbad : ∀ J : Finset (Fin m), (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4) →
          (∑ τ ∈ ν'.supp, if τ.Good L R β d₀ J then 0 else ν'.wt τ) ≤ β := by
        intro J hJ
        have h1 := hcon ⟨J, hJ⟩
        have : (∑ τ ∈ ν'.supp, if τ.Good L R β d₀ J then 0 else ν'.wt τ)
            = ∑ i : ι, if ¬ i.1.Good L R β d₀ J then ν i else 0 := by
          show (∑ τ ∈ (Finset.univ : Finset ι).image Subtype.val, _) = _
          rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hg : i.1.Good L R β d₀ J
          · simp [ν', hg]
          · simp [ν', hg, i.2]
        rw [this]; exact h1
      have hE := hent ν' hbad
      have hsum : (∑ τ ∈ ν'.supp, ν'.wt τ * τ.rate) = ∑ i : ι, ν i * i.1.rate := by
        show (∑ τ ∈ (Finset.univ : Finset ι).image Subtype.val, _) = _
        rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
        apply Finset.sum_congr rfl
        intro i _
        simp [ν', i.2]
      rw [hsum] at hE
      -- Θ₃ ≤ Θ
      have hHk : 0 ≤ Hk P S C (k * c) := by
        unfold Hk
        exact div_nonneg (Real.log_natCast_nonneg _) (by positivity)
      have hrp : 0 ≤ a ^ (-(1 : ℝ) / 3) := Real.rpow_nonneg ha _
      have hΘ : (1 + C₃ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) + C₃ * a ^ (-(1 : ℝ) / 3) ≤ Θ := by
        show _ ≤ (1 + (C₃ + 1) * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
          (C₃ + 1) * a ^ (-(1 : ℝ) / 3)
        nlinarith [mul_nonneg hrp hHk]
      have hpos : 0 < ∑ i : ι, ν i * (i.1.rate - Θ) := by
        apply Finset.sum_pos'
        · intro i _; exact mul_nonneg (hν.1 i) (by linarith [i.2])
        · by_contra hno
          push_neg at hno
          have h0 : ∀ i : ι, ν i = 0 := by
            intro i
            have := hno i (Finset.mem_univ _)
            have h2 : 0 < i.1.rate - Θ := by linarith [i.2]
            nlinarith [hν.1 i]
          have := hν.2
          simp [h0] at this
      have hsplit : ∑ i : ι, ν i * (i.1.rate - Θ) = (∑ i : ι, ν i * i.1.rate) - Θ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hν.2, one_mul]
      linarith
    obtain ⟨μ', hμ', hμ⟩ := Proofs.minimax_aux (fun (i : ι) (j : κ) => ¬ i.1.Good L R β d₀ j.1) β
      (fun ν hν => by
        obtain ⟨j, hj⟩ := hlt ν hν
        exact ⟨j, by convert hj⟩)
    let p : Finset (Fin m) → Prop := fun J => (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4)
    have hsumP : ∀ F : Finset (Fin m) → ℝ, (∀ J, ¬ p J → F J = 0) →
        ∑ J, F J = ∑ j : κ, F j.1 := by
      intro F hF
      have h1 := Finset.sum_subtype (p := p) (F := Subtype.fintype _) (Finset.univ.filter p) (fun J => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) F
      have h2 : ∑ J, F J = ∑ J ∈ Finset.univ.filter p, F J :=
        (Finset.sum_filter_of_ne (fun J _ hne => by
          by_contra h; exact hne (hF J h))).symm
      convert h2.trans h1
    let wμ : Finset (Fin m) → ℝ := fun J => if h : p J then μ' ⟨J, h⟩ else 0
    have hwμ : ∀ j : κ, wμ j.1 = μ' j := by
      intro j
      show (if h : p j.1 then μ' ⟨j.1, h⟩ else 0) = μ' j
      rw [dif_pos j.2]
    have hwμ0 : ∀ J, ¬ p J → wμ J = 0 := by
      intro J hJ
      show (if h : p J then μ' ⟨J, h⟩ else 0) = 0
      rw [dif_neg hJ]
    refine ⟨⟨wμ, fun J => ?_, ?_⟩, ?_, ?_⟩
    · by_cases h : p J
      · show 0 ≤ (if h : p J then μ' ⟨J, h⟩ else 0)
        rw [dif_pos h]; exact hμ'.1 _
      · rw [hwμ0 J h]
    · rw [hsumP wμ (fun J h => hwμ0 J h)]
      simp only [hwμ]; exact hμ'.2
    · intro J hJ
      by_contra h
      exact hJ (hwμ0 J h)
    · intro τ hτ
      have h := hμ ⟨τ, hτ⟩
      unfold Law.prob
      have h2 : ∑ J, (if ¬ τ.Good L R β d₀ J then wμ J else 0)
          = ∑ j : κ, (if ¬ τ.Good L R β d₀ j.1 then wμ j.1 else 0) :=
        hsumP _ (fun J hJ => by rw [hwμ0 J hJ]; split_ifs <;> rfl)
      have h' : β < ∑ j : κ, (if ¬ τ.Good L R β d₀ j.1 then μ' j else 0) := by convert h
      have h3 : ∑ j : κ, (if ¬ τ.Good L R β d₀ j.1 then μ' j else 0)
          = ∑ J, (if ¬ τ.Good L R β d₀ J then wμ J else 0) :=
        (Finset.sum_congr rfl (fun j _ => by rw [hwμ j])).trans h2.symm
      refine lt_of_lt_of_eq h' (h3.trans ?_)
      apply Finset.sum_congr rfl
      intro J _
      by_cases hg : τ.Good L R β d₀ J <;> simp [hg]

end LocalCount.Level
