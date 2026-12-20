import LocalCount.Level.OneLevelRefine
import LocalCount.Level.OneLevelRep

/-!
# Proposition 3.1, the `H_k(𝒞')` bound (round 16; paper section 3.4)

`hk_core`: for any law `μ` having the property of Lemma 3.3 (every type of rate above `Θ` is bad
with `μ`-probability above `β`), the output lists `𝒞'` of the `(R, μ, ε)`-round satisfy

  log |𝒴_k(𝒞')| ≤ Θ k u + k log(2t+2) + k (m/θ) (ν - log ε),

with `θ = m^{4/5}`, `ν` the catalogue exponent of `cheap_classes`.  The proof follows the paper:
fix labels and signs (pigeonhole), run the refinement loop, and check the resulting type is bad
with probability at most `β` (Markov on `I(J)`).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts) {m t : ℕ}

lemma mem_WS_of_anchor (A : Fin t → IVec m) (S' : Finset (Fin t)) (G : Fin t → Fin t → ℤ)
    (i : Fin t) (x x' : IVec m) (hx : ∀ j ∈ S', ∑ k, x k * A j k = G i j)
    (hx' : ∀ j ∈ S', ∑ k, x' k * A j k = G i j) :
    toVec x - toVec x' ∈ WS A S' := by
  unfold WS
  rw [Submodule.mem_iInf]
  intro j
  rw [Submodule.mem_iInf]
  intro hj
  unfold perp
  rw [LinearMap.mem_ker, dotLin_apply]
  have h1 : ((∑ k, x k * A j k : ℤ) : ℚ) = ((G i j : ℤ) : ℚ) := by rw [hx j hj]
  have h2 : ((∑ k, x' k * A j k : ℤ) : ℚ) = ((G i j : ℤ) : ℚ) := by rw [hx' j hj]
  rw [Int.cast_sum] at h1 h2
  have e : ∑ k, toVec (A j) k * (toVec x - toVec x') k =
      (∑ k, ((x k * A j k : ℤ) : ℚ)) - ∑ k, ((x' k * A j k : ℤ) : ℚ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    simp only [toVec, Pi.sub_apply]
    push_cast
    ring
  rw [e, h1, h2, sub_self]

theorem hk_core (P : RowProblem m t) (S : Finset (Fin t)) (aS : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P aS S i) (k : ℕ) (hk : 1 ≤ k)
    (A : Fin t → IVec m) (R ε β θ ν Θ : ℝ) (μ : Law m)
    (hR : 1 ≤ R) (hε0 : 0 < ε) (hε2 : ε ≤ 1 / 2) (hβ : 0 < β) (hεβ : ε ≤ β * β)
    (hθ : 0 < θ) (hν : 0 ≤ ν)
    (hcat : ∀ W' : Sub m, (classesMod ((box m m).filter fun x =>
        normSq x ≤ m ∧ CheapWith L.Phi L.U R W' x) (orth (L.U R W')) : ℝ) ≤ Real.exp ν)
    (hμ : ∀ τ : TypeT (Zset P S C) k P.u, Θ < τ.rate →
      β < μ.prob fun J => ¬ τ.Good L R β (k * θ) J)
    (S' : Finset (Fin t)) (hS' : S' = round L A R μ ε S)
    (C' : Fin t → Finset (IVec m)) (hC' : C' = outLists L P A R μ ε S' C) :
    Real.log (Ysums P S' C' k).card ≤ Θ * (k * P.u) +
      k * Real.log (2 * ((t : ℝ) + 1)) + k * ((m : ℝ) / θ * (ν - Real.log ε)) := by
  have hSS' : S ⊆ S' := by rw [hS']; exact subset_round L A R μ ε S
  have hC'C : ∀ i, C' i ⊆ C i := by
    intro i x hx
    rw [hC'] at hx
    exact (Finset.mem_filter.1 hx).1
  have hmem : ∀ i, i ∉ S' → ∀ x ∈ C' i, IsSign x ∧ (∀ j ∈ S', ∑ k, x k * A j k = P.G i j) ∧
      1 - ε ≤ μ.prob (fun J => Cheap L R (WS A S' ⊓ E J) x) := by
    intro i hi x hx
    have hxC := hC'C i hx
    have hiS : i ∉ S := fun h => hi (hSS' h)
    refine ⟨isSign_of_mem_K (hC i hiS hxC), ?_⟩
    rw [hC'] at hx
    exact (Finset.mem_filter.1 hx).2
  have hm1 : 1 ≤ m := by have := P.two_le_m; omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu0 : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
  -- a representation exists
  have hρ0 : ∃ ρ : Rep m k, ρ ∈ reps (Zset P S' C') k P.u := by
    refine ⟨⟨fun _ => true, fun _ => 0⟩, ?_⟩
    unfold reps
    rw [Finset.mem_filter, Finset.mem_image]
    refine ⟨⟨(fun _ => true, fun _ => 0), ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
      unfold Zset
      exact Finset.mem_insert_self _ _
    · have : normSq (Rep.val (⟨fun _ => true, fun _ => (0 : IVec m)⟩ : Rep m k)) = 0 := by
        simp [normSq, Rep.val]
      rw [this]
      positivity
  obtain ⟨ρ0, hρ0⟩ := hρ0
  haveI : Nonempty (Rep m k) := ⟨ρ0⟩
  have hYne : (Ysums P S' C' k).Nonempty := ⟨Rep.val ρ0, Finset.mem_image_of_mem _ hρ0⟩
  have hYmem : ∀ y ∈ Ysums P S' C' k, ∃ ρ ∈ reps (Zset P S' C') k P.u, Rep.val ρ = y := by
    intro y hy
    obtain ⟨ρ, hρ, hρy⟩ := Finset.mem_image.1 hy
    exact ⟨ρ, hρ, hρy⟩
  obtain ⟨r, hr⟩ : ∃ r : IVec m → Rep m k, ∀ y ∈ Ysums P S' C' k,
      r y ∈ reps (Zset P S' C') k P.u ∧ (r y).val = y := by
    refine ⟨Function.invFunOn Rep.val (reps (Zset P S' C') k P.u : Set (Rep m k)), ?_⟩
    intro y hy
    obtain ⟨ρ, hρ, hρy⟩ := hYmem y hy
    exact Function.invFunOn_pos ⟨ρ, hρ, hρy⟩
  have hF0inj : Set.InjOn r ↑(Ysums P S' C' k) := by
    intro y hy y' hy' h
    calc y = (r y).val := ((hr y hy).2).symm
      _ = (r y').val := by rw [h]
      _ = y' := (hr y' hy').2
  obtain ⟨F0, hF0⟩ : ∃ F0 : Finset (Rep m k), F0 = (Ysums P S' C' k).image r := ⟨_, rfl⟩
  have hF0card : F0.card = (Ysums P S' C' k).card := by
    rw [hF0]; exact Finset.card_image_of_injOn hF0inj
  have hF0eq : ∀ ρ ∈ F0, r (Rep.val ρ) = ρ ∧ ρ ∈ reps (Zset P S' C') k P.u := by
    intro ρ hρ
    rw [hF0] at hρ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hρ
    refine ⟨?_, (hr y hy).1⟩
    rw [(hr y hy).2]
  have hF0ne : F0.Nonempty := by rw [hF0]; exact hYne.image r
  -- pattern of signs and labels
  obtain ⟨pat, hpat⟩ : ∃ pat : Rep m k → (Fin k → Bool × Option (Fin t)),
      ∀ ρ ℓ, pat ρ ℓ = (ρ.σ ℓ, lab P S' C' (ρ.z ℓ)) := ⟨fun ρ ℓ => (ρ.σ ℓ, lab P S' C' (ρ.z ℓ)),
        fun _ _ => rfl⟩
  obtain ⟨pt, -, hpt⟩ := exists_fiber F0 Finset.univ pat (fun _ _ => Finset.mem_univ _) hF0ne
  obtain ⟨F1, hF1⟩ : ∃ F1 : Finset (Rep m k), F1 = F0.filter (fun ρ => pat ρ = pt) := ⟨_, rfl⟩
  have hF1F0 : F1 ⊆ F0 := by rw [hF1]; exact Finset.filter_subset _ _
  have hF1pat : ∀ ρ ∈ F1, pat ρ = pt := by
    intro ρ hρ; rw [hF1] at hρ; exact (Finset.mem_filter.1 hρ).2
  have hcardpat : (Finset.univ : Finset (Fin k → Bool × Option (Fin t))).card =
      (2 * (t + 1)) ^ k := by
    rw [Finset.card_univ]
    first | (simp; done) | (simp [Fintype.card_fun]; done) | (simp [Fintype.card_pi]; done)
  have hpt' : F0.card ≤ (2 * (t + 1)) ^ k * F1.card := by
    rw [hF1, ← hcardpat]
    exact hpt
  have hF1pos : 0 < F1.card := by
    by_contra h
    have h0 : F1.card = 0 := by omega
    rw [h0, mul_zero] at hpt'
    have := hF0ne.card_pos
    omega
  have hF1ne : F1.Nonempty := Finset.card_pos.1 hF1pos
  have hpt'' : (F0.card : ℝ) ≤ (2 * ((t : ℝ) + 1)) ^ k * F1.card := by exact_mod_cast hpt'
  have hF1σ : ∀ ρ ∈ F1, ∀ ℓ, ρ.σ ℓ = (pt ℓ).1 := by
    intro ρ hρ ℓ
    have := congrArg Prod.fst (congrFun (hF1pat ρ hρ) ℓ)
    rw [hpat] at this
    exact this
  have hF1lab : ∀ ρ ∈ F1, ∀ ℓ, lab P S' C' (ρ.z ℓ) = (pt ℓ).2 := by
    intro ρ hρ ℓ
    have := congrArg Prod.snd (congrFun (hF1pat ρ hρ) ℓ)
    rw [hpat] at this
    exact this
  have hF1reps : ∀ ρ ∈ F1, ρ ∈ reps (Zset P S' C') k P.u := fun ρ hρ => (hF0eq ρ (hF1F0 hρ)).2
  have hz_mem : ∀ ρ ∈ F1, ∀ ℓ, ρ.z ℓ ∈ Zset P S' C' :=
    fun ρ hρ ℓ => mem_reps_z (hF1reps ρ hρ) ℓ
  -- position data
  obtain ⟨hh, hhsome⟩ : ∃ hh : Fin k → IVec m, ∀ ℓ i, (pt ℓ).2 = some i → hh ℓ = P.h i :=
    ⟨fun ℓ => Option.elim (pt ℓ).2 0 P.h, fun ℓ i h => by simp [h]⟩
  obtain ⟨xv, hxv⟩ : ∃ xv : Fin k → Rep m k → IVec m,
      ∀ ℓ ρ j, xv ℓ ρ j = hh ℓ j + 2 * ρ.z ℓ j :=
    ⟨fun ℓ ρ j => hh ℓ j + 2 * ρ.z ℓ j, fun _ _ _ => rfl⟩
  obtain ⟨V0, hV0none, hV0some⟩ : ∃ V0 : Fin k → Sub m, (∀ ℓ, (pt ℓ).2 = none → V0 ℓ = ⊥) ∧
      (∀ ℓ i, (pt ℓ).2 = some i → V0 ℓ = WS A S') :=
    ⟨fun ℓ => if (pt ℓ).2 = none then ⊥ else WS A S', fun ℓ h => by simp [h],
      fun ℓ i h => by simp [h]⟩
  have hkey : ∀ ρ ∈ F1, ∀ ℓ i, (pt ℓ).2 = some i → i ∉ S' ∧ ∃ x ∈ C' i, xv ℓ ρ = x := by
    intro ρ hρ ℓ i hi
    have hl : lab P S' C' (ρ.z ℓ) = some i := by rw [hF1lab ρ hρ ℓ, hi]
    obtain ⟨hiS, x, hx, hchg⟩ := lab_spec P S' C' hl
    refine ⟨hiS, x, hx, ?_⟩
    funext j
    rw [hxv, hhsome ℓ i hi, ← hchg]
    exact chg_sign_eq (hmem i hiS x hx).1 (P.h_sign i) j
  have hpos : ∀ ℓ, V0 ℓ = ⊥ ∨ ∀ ρ ∈ F1, (xv ℓ ρ ∈ box m m ∧ normSq (xv ℓ ρ) ≤ m) ∧
      1 - ε ≤ μ.prob (fun J => Cheap L R (WS A S' ⊓ E J) (xv ℓ ρ)) := by
    intro ℓ
    rcases hpt2 : (pt ℓ).2 with _ | i
    · left; exact hV0none ℓ hpt2
    · right
      intro ρ hρ
      obtain ⟨hiS, x, hx, hxe⟩ := hkey ρ hρ ℓ i hpt2
      obtain ⟨hsg, -, hch⟩ := hmem i hiS x hx
      rw [hxe]
      exact ⟨⟨sign_mem_box hsg hm1, le_of_eq (by rw [sign_normSq hsg])⟩, hch⟩
  have hinv0 : ∀ ℓ, ∀ ρ ∈ F1, ∀ ρ' ∈ F1,
      toVec (ρ.z ℓ) - toVec (ρ'.z ℓ) ∈ V0 ℓ := by
    intro ℓ ρ hρ ρ' hρ'
    rcases hpt2 : (pt ℓ).2 with _ | i
    · rw [hV0none ℓ hpt2]
      have h1 : ρ.z ℓ = 0 := lab_none P S' C' (hz_mem ρ hρ ℓ) (by rw [hF1lab ρ hρ ℓ, hpt2])
      have h2 : ρ'.z ℓ = 0 := lab_none P S' C' (hz_mem ρ' hρ' ℓ) (by rw [hF1lab ρ' hρ' ℓ, hpt2])
      rw [h1, h2, sub_self]
      exact Submodule.zero_mem _
    · rw [hV0some ℓ i hpt2]
      obtain ⟨hiS, x, hx, hxe⟩ := hkey ρ hρ ℓ i hpt2
      obtain ⟨hiS', x', hx', hxe'⟩ := hkey ρ' hρ' ℓ i hpt2
      have hd : toVec (ρ.z ℓ) - toVec (ρ'.z ℓ) = (1 / 2 : ℚ) • (toVec x - toVec x') := by
        rw [← hxe, ← hxe']
        funext j
        simp only [Pi.sub_apply, Pi.smul_apply, toVec, hxv, smul_eq_mul]
        push_cast
        ring
      rw [hd]
      exact Submodule.smul_mem _ _ (mem_WS_of_anchor A S' P.G i x x'
        (hmem i hiS x hx).2.1 (hmem i hiS' x' hx').2.1)
  have hxz : ∀ ℓ ρ ρ', toVec (ρ.z ℓ) - toVec (ρ'.z ℓ) =
      (1 / 2 : ℚ) • (toVec (xv ℓ ρ) - toVec (xv ℓ ρ')) := by
    intro ℓ ρ ρ'
    funext j
    simp only [Pi.sub_apply, Pi.smul_apply, toVec, hxv, smul_eq_mul]
    push_cast
    ring
  have hV0dim : ∀ ℓ, (dim (V0 ℓ) : ℝ) ≤ (m : ℝ) := fun ℓ => by exact_mod_cast dim_le_m (V0 ℓ)
  obtain ⟨F', V', hF'F1, hF'ne, hV'V0, hinv', hend', hcard'⟩ :=
    refine_loop L (WS A S') μ hε0 hε2 hθ hν (fun J => hcat (WS A S' ⊓ E J)) xv
      (fun ℓ ρ => toVec (ρ.z ℓ)) hxz V0 hV0dim F1 hF1ne hinv0 hpos
  -- the type
  have hsub : F' ⊆ reps (Zset P S C) k P.u := fun ρ hρ =>
    reps_mono (Zset_mono P hSS' hC'C) k P.u (hF1reps ρ (hF'F1 hρ))
  have hinj : Set.InjOn Rep.val (F' : Set (Rep m k)) := by
    intro ρ hρ ρ' hρ' h
    have h1 := (hF0eq ρ (hF1F0 (hF'F1 hρ))).1
    have h2 := (hF0eq ρ' (hF1F0 (hF'F1 hρ'))).1
    calc ρ = r (Rep.val ρ) := h1.symm
      _ = r (Rep.val ρ') := by rw [h]
      _ = ρ' := h2
  obtain ⟨τ, hτ⟩ : ∃ τ : TypeT (Zset P S C) k P.u, τ.reps = F' :=
    ⟨⟨F', hF'ne, hsub, hinj⟩, rfl⟩
  have hWV : ∀ ℓ, V' ℓ ≤ WS A S' := by
    intro ℓ
    refine (hV'V0 ℓ).trans ?_
    rcases hpt2 : (pt ℓ).2 with _ | i
    · rw [hV0none ℓ hpt2]; exact bot_le
    · rw [hV0some ℓ i hpt2]
  have hnotbad : ¬ (β < μ.prob fun J => ¬ τ.Good L R β (k * θ) J) := by
    intro hbad
    have hI : μ.prob (fun J => ¬ τ.Good L R β (k * θ) J) ≤
        μ.prob (fun J => 2 * β * k <
          ((Finset.univ.filter fun ℓ => θ <
            (drop (V' ℓ) (L.U R (WS A S' ⊓ E J)) : ℝ)).card : ℝ)) := by
      apply Law.prob_mono
      intro J hJ
      by_contra hcon
      push_neg at hcon
      apply hJ
      unfold TypeT.Good
      refine ⟨Finset.univ.filter fun ℓ => θ < (drop (V' ℓ) (L.U R (WS A S' ⊓ E J)) : ℝ),
        hcon, ?_⟩
      refine good_dim L τ V' (WS A S') hR hθ.le J ?_ ?_ hWV _ ?_
      · intro ρ hρ ρ' hρ'
        rw [hτ] at hρ hρ'
        funext ℓ
        rw [hF1σ ρ (hF'F1 hρ) ℓ, hF1σ ρ' (hF'F1 hρ') ℓ]
      · intro ℓ ρ hρ ρ' hρ'
        rw [hτ] at hρ hρ'
        exact hinv' ℓ ρ hρ ρ' hρ'
      · intro ℓ hℓ
        by_contra hc
        push_neg at hc
        exact hℓ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    have hM := markov_card μ
      (fun ℓ J => θ < (drop (V' ℓ) (L.U R (WS A S' ⊓ E J)) : ℝ)) hk hβ hεβ
      (fun ℓ => not_lt.1 (hend' ℓ))
    linarith
  have hrate : ¬ Θ < τ.rate := fun h => hnotbad (hμ τ h)
  have hF'pos : (0 : ℝ) < F'.card := by exact_mod_cast hF'ne.card_pos
  have hupos : (0 : ℝ) < k * P.u := mul_pos hk0 hu0
  have hrate' : Real.log F'.card ≤ Θ * (k * P.u) := by
    have h := not_lt.1 hrate
    have e : τ.rate = Real.log F'.card / (k * P.u) := by
      unfold TypeT.rate; rw [hτ]
    rw [e, div_le_iff₀ hupos] at h
    exact h
  have hYpos : (0 : ℝ) < (Ysums P S' C' k).card := by exact_mod_cast hYne.card_pos
  have ht0 : (0 : ℝ) < 2 * ((t : ℝ) + 1) := by positivity
  have hYle : ((Ysums P S' C' k).card : ℝ) ≤ (2 * ((t : ℝ) + 1)) ^ k *
      (F'.card * Real.exp (k * ((m : ℝ) / θ * (ν - Real.log ε)))) := by
    calc ((Ysums P S' C' k).card : ℝ) = (F0.card : ℝ) := by rw [hF0card]
      _ ≤ (2 * ((t : ℝ) + 1)) ^ k * F1.card := hpt''
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard' (by positivity)
  have hlog := Real.log_le_log hYpos hYle
  rw [Real.log_mul (pow_pos ht0 k).ne' (mul_pos hF'pos (Real.exp_pos _)).ne', Real.log_pow,
    Real.log_mul hF'pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
  linarith

end LocalCount.Level
