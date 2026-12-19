import LocalCount.Level.OneLevelDim
import LocalCount.Level.OneLevelRound

/-!
# Proposition 3.1, Hk bound: representations, labels, goodness, Markov (round 16)

Support lemmas for the proof of the `H_k(𝒞')` bound (paper section 3.4):

* the round only adds rows (`subset_round`);
* sign vectors, the change vector `chg`, and `Zset` / `reps` monotonicity;
* labels of summands (`lab`);
* `toVec` of values and partial sums of representations;
* `good_dim` : a family whose position spaces `V*_ℓ` have small `drop` is good (paper's final
  `dim` chain);
* `markov_card` : Markov's inequality for `|I(J)|`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts) {m t : ℕ}

/-! ### The round only adds rows -/

theorem roundStep_superset (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S : Finset (Fin t)) :
    S ⊆ roundStep L a R μ ε S := by
  unfold roundStep
  split_ifs with hb
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.refl _

theorem subset_round (a : Fin t → IVec m) (R : ℝ) (μ : Law m) (ε : ℝ) (S₀ : Finset (Fin t)) :
    S₀ ⊆ round L a R μ ε S₀ := by
  have key : ∀ n : ℕ, S₀ ⊆ (roundStep L a R μ ε)^[n] S₀ := by
    intro n
    induction n with
    | zero => exact Finset.Subset.refl _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (roundStep_superset L a R μ ε _)
  exact key t

/-! ### Sign vectors -/

lemma isSign_of_mem_signVecs {x : IVec m} (h : x ∈ signVecs m) : IsSign x := by
  unfold signVecs at h
  rw [Fintype.mem_piFinset] at h
  intro i
  have := h i
  simpa using this

lemma isSign_of_mem_K {P : RowProblem m t} {a : Fin t → IVec m} {S : Finset (Fin t)} {i : Fin t}
    {x : IVec m} (h : x ∈ K P a S i) : IsSign x := by
  unfold K at h
  exact isSign_of_mem_signVecs (Finset.mem_filter.1 h).1

lemma chg_sign_eq {x h : IVec m} (hx : IsSign x) (hh : IsSign h) (k : Fin m) :
    h k + 2 * chg x h k = x k := by
  rcases hx k with h1 | h1 <;> rcases hh k with h2 | h2 <;> (simp only [chg, h1, h2]) <;> omega

lemma sign_mem_box {x : IVec m} (hx : IsSign x) (hm : 1 ≤ m) : x ∈ box m m := by
  unfold box
  rw [Fintype.mem_piFinset]
  intro k
  rw [Finset.mem_Icc]
  have : (1 : ℤ) ≤ m := by exact_mod_cast hm
  rcases hx k with h | h <;> rw [h] <;> constructor <;> omega

lemma sign_normSq {x : IVec m} (hx : IsSign x) : normSq x = m := by
  unfold normSq
  have : ∀ i, x i ^ 2 = 1 := fun i => by rcases hx i with h | h <;> rw [h] <;> norm_num
  simp [this]

/-! ### `toVec` -/

lemma toVec_sub' (x y : IVec m) : toVec (x - y) = toVec x - toVec y := by
  funext i; simp [toVec]

lemma toVec_sum' {ι : Type*} (s : Finset ι) (f : ι → IVec m) :
    toVec (∑ ℓ ∈ s, f ℓ) = ∑ ℓ ∈ s, toVec (f ℓ) := by
  funext i; simp [toVec, Finset.sum_apply, Int.cast_sum]

lemma toVec_zsmul (c : ℤ) (x : IVec m) : toVec (c • x) = (c : ℚ) • toVec x := by
  funext i; simp [toVec]

lemma toVec_add' (x y : IVec m) : toVec (x + y) = toVec x + toVec y := by
  funext i; simp [toVec]

lemma toVec_part {k : ℕ} (ρ : Rep m k) (s : Finset (Fin k)) :
    toVec (ρ.part s) = ∑ ℓ ∈ s, ((sg (ρ.σ ℓ) : ℤ) : ℚ) • toVec (ρ.z ℓ) := by
  unfold Rep.part
  rw [toVec_sum']
  apply Finset.sum_congr rfl
  intro ℓ _
  rw [toVec_zsmul]

lemma toVec_val {k : ℕ} (ρ : Rep m k) :
    toVec ρ.val = ∑ ℓ, ((sg (ρ.σ ℓ) : ℤ) : ℚ) • toVec (ρ.z ℓ) := by
  have : ρ.val = ρ.part Finset.univ := rfl
  rw [this, toVec_part]

/-! ### `Zset` and `reps` -/

lemma mem_reps_z {Z : Finset (IVec m)} {k u : ℕ} {ρ : Rep m k} (h : ρ ∈ reps Z k u) (ℓ : Fin k) :
    ρ.z ℓ ∈ Z := by
  unfold reps at h
  rw [Finset.mem_filter, Finset.mem_image] at h
  obtain ⟨⟨p, hp, hpρ⟩, _⟩ := h
  rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
  have : ρ.z ℓ = p.2 ℓ := by rw [← hpρ]
  rw [this]
  exact hp.2 ℓ

lemma reps_mono {Z Z' : Finset (IVec m)} (hZ : Z ⊆ Z') (k u : ℕ) : reps Z k u ⊆ reps Z' k u := by
  intro ρ hρ
  unfold reps at hρ ⊢
  rw [Finset.mem_filter, Finset.mem_image] at hρ ⊢
  obtain ⟨⟨p, hp, hpρ⟩, hn⟩ := hρ
  refine ⟨⟨p, ?_, hpρ⟩, hn⟩
  rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp ⊢
  exact ⟨hp.1, fun ℓ => hZ (hp.2 ℓ)⟩

lemma Zset_mono (P : RowProblem m t) {S S' : Finset (Fin t)} (hS : S ⊆ S')
    {C C' : Fin t → Finset (IVec m)} (hC : ∀ i, C' i ⊆ C i) : Zset P S' C' ⊆ Zset P S C := by
  intro z hz
  unfold Zset at hz ⊢
  rw [Finset.mem_insert] at hz ⊢
  rcases hz with h | h
  · exact Or.inl h
  · right
    rw [Finset.mem_biUnion] at h ⊢
    obtain ⟨i, hi, hz⟩ := h
    refine ⟨i, ?_, ?_⟩
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, fun h => hi.2 (hS h)⟩
    · rw [Finset.mem_image] at hz ⊢
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x, hC i hx, rfl⟩

/-! ### Labels of summands -/

variable (P : RowProblem m t) (S' : Finset (Fin t)) (C' : Fin t → Finset (IVec m))

/-- A label of a summand: some `i ∉ S'` and `x ∈ 𝒞'_i` with `chg x h_i = z`, if there is one. -/
def lab (z : IVec m) : Option (Fin t) :=
  if hz : ∃ i, i ∉ S' ∧ ∃ x ∈ C' i, chg x (P.h i) = z then some hz.choose else none

lemma lab_spec {z : IVec m} {i : Fin t} (h : lab P S' C' z = some i) :
    i ∉ S' ∧ ∃ x ∈ C' i, chg x (P.h i) = z := by
  unfold lab at h
  by_cases hz : ∃ i, i ∉ S' ∧ ∃ x ∈ C' i, chg x (P.h i) = z
  · rw [dif_pos hz] at h
    have := Option.some.inj h
    rw [← this]
    exact hz.choose_spec
  · rw [dif_neg hz] at h
    exact Option.noConfusion h

lemma lab_none {z : IVec m} (hz : z ∈ Zset P S' C') (h : lab P S' C' z = none) : z = 0 := by
  unfold Zset at hz
  rw [Finset.mem_insert] at hz
  rcases hz with h0 | h0
  · exact h0
  · exfalso
    rw [Finset.mem_biUnion] at h0
    obtain ⟨i, hi, hz⟩ := h0
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, hxz⟩ := hz
    have hex : ∃ i, i ∉ S' ∧ ∃ x ∈ C' i, chg x (P.h i) = z := ⟨i, hi.2, x, hx, hxz⟩
    unfold lab at h
    rw [dif_pos hex] at h
    exact Option.noConfusion h

/-! ### Probability facts -/

lemma Law.prob_mono {m : ℕ} (μ : Law m) {p q : Finset (Fin m) → Prop} (h : ∀ J, p J → q J) :
    μ.prob p ≤ μ.prob q := by
  unfold Law.prob
  apply Finset.sum_le_sum
  intro J _
  by_cases hp : p J
  · rw [if_pos hp, if_pos (h J hp)]
  · rw [if_neg hp]
    split_ifs
    · exact μ.nonneg J
    · exact le_rfl

/-- Markov's inequality for the number of positions `ℓ` with `q ℓ J`. -/
theorem markov_card {m k : ℕ} (μ : Law m) (q : Fin k → Finset (Fin m) → Prop) {β ε : ℝ}
    (hk : 0 < k) (hβ : 0 < β) (hε : ε ≤ β * β)
    (hprob : ∀ ℓ, μ.prob (fun J => q ℓ J) ≤ 2 * ε) :
    μ.prob (fun J => 2 * β * k < ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ)) ≤ β := by
  have h1 : ∑ J, μ.w J * ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ) =
      ∑ ℓ, μ.prob (fun J => q ℓ J) := by
    calc ∑ J, μ.w J * ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ)
        = ∑ J, ∑ ℓ, (if q ℓ J then μ.w J else 0) := by
          apply Finset.sum_congr rfl
          intro J _
          rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro ℓ _
          split_ifs <;> simp
      _ = ∑ ℓ, ∑ J, (if q ℓ J then μ.w J else 0) := Finset.sum_comm
      _ = _ := rfl
  have h2 : ∑ ℓ, μ.prob (fun J => q ℓ J) ≤ k * (2 * ε) := by
    calc ∑ ℓ, μ.prob (fun J => q ℓ J) ≤ ∑ _ℓ : Fin k, (2 * ε) :=
          Finset.sum_le_sum (fun ℓ _ => hprob ℓ)
      _ = k * (2 * ε) := by simp
  have h3 : (2 * β * k) * μ.prob (fun J => 2 * β * k <
      ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ)) ≤
      ∑ J, μ.w J * ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ) := by
    unfold Law.prob
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J _
    split_ifs with h
    · have := mul_le_mul_of_nonneg_left h.le (μ.nonneg J)
      linarith
    · rw [mul_zero]
      exact mul_nonneg (μ.nonneg J) (Nat.cast_nonneg _)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  generalize hPb : μ.prob (fun J => 2 * β * k <
      ((Finset.univ.filter fun ℓ => q ℓ J).card : ℝ)) = Pb at h3 ⊢
  have h4 : (2 * β * k) * Pb ≤ k * (2 * ε) := h3.trans (h1.le.trans h2)
  have h5 : β * Pb ≤ ε := by
    have : k * (β * Pb) ≤ k * ε := by nlinarith
    exact le_of_mul_le_mul_left this hk'
  by_contra hnot
  push_neg at hnot
  nlinarith [mul_lt_mul_of_pos_left hnot hβ]

/-! ### Goodness from small drops -/

/-- The paper's final dimension chain: if the position spaces `V*_ℓ` lie in `W`, contain the
differences of the `ℓ`-th summands of the family, and `drop (V*_ℓ) U_J ≤ θ` for `ℓ ∉ I`, then every
class `F_{I,b}` has `dim U_R(V_{I,b} ∩ E_J) ≤ k θ`. -/
theorem good_dim {Z : Finset (IVec m)} {k u : ℕ} (τ : TypeT Z k u) (Vs : Fin k → Sub m)
    (W : Sub m) {R θ : ℝ} (hR : 1 ≤ R) (hθ : 0 ≤ θ) (J : Finset (Fin m))
    (hσ : ∀ ρ ∈ τ.reps, ∀ ρ' ∈ τ.reps, ρ.σ = ρ'.σ)
    (hinv : ∀ ℓ, ∀ ρ ∈ τ.reps, ∀ ρ' ∈ τ.reps, toVec (ρ.z ℓ) - toVec (ρ'.z ℓ) ∈ Vs ℓ)
    (hW : ∀ ℓ, Vs ℓ ≤ W) (I : Finset (Fin k))
    (hI : ∀ ℓ, ℓ ∉ I → (drop (Vs ℓ) (L.U R (W ⊓ E J)) : ℝ) ≤ θ) :
    ∀ ρ ∈ τ.reps, (dim (L.U R (τ.V I (ρ.part I) ⊓ E J)) : ℝ) ≤ k * θ := by
  intro ρ hρ
  set X : Sub m := (Iᶜ).sup Vs with hX
  have hVX : τ.V I (ρ.part I) ≤ X := by
    unfold TypeT.V
    apply Submodule.span_le.2
    rintro v ⟨ρ1, h1, ρ2, h2, hp1, hp2, rfl⟩
    have hσ12 : ρ1.σ = ρ2.σ := hσ ρ1 h1 ρ2 h2
    have e1 : toVec ρ1.val - toVec ρ2.val =
        ∑ ℓ, ((sg (ρ1.σ ℓ) : ℤ) : ℚ) • (toVec (ρ1.z ℓ) - toVec (ρ2.z ℓ)) := by
      rw [toVec_val, toVec_val, ← hσ12, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ℓ _
      rw [smul_sub]
    have e2 : ∑ ℓ ∈ I, ((sg (ρ1.σ ℓ) : ℤ) : ℚ) • (toVec (ρ1.z ℓ) - toVec (ρ2.z ℓ)) = 0 := by
      have h3 : toVec (ρ1.part I) = toVec (ρ2.part I) := by rw [hp1, hp2]
      rw [toVec_part, toVec_part, ← hσ12] at h3
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h3
      exact (Finset.sum_congr rfl (fun ℓ _ => smul_sub _ _ _)).trans h3
    have e3 := Finset.sum_add_sum_compl I
      (fun ℓ => ((sg (ρ1.σ ℓ) : ℤ) : ℚ) • (toVec (ρ1.z ℓ) - toVec (ρ2.z ℓ)))
    rw [e2, zero_add] at e3
    rw [e1, ← e3]
    apply Submodule.sum_mem
    intro ℓ hℓ
    have hmem : toVec (ρ1.z ℓ) - toVec (ρ2.z ℓ) ∈ Vs ℓ := hinv ℓ ρ1 h1 ρ2 h2
    have hle : Vs ℓ ≤ X := Finset.le_sup (f := Vs) hℓ
    exact hle (Submodule.smul_mem _ _ hmem)
  have hXW : X ≤ W := Finset.sup_le (fun ℓ _ => hW ℓ)
  set UJ : Sub m := L.U R (W ⊓ E J) with hUJ
  have hY1 : L.U R (τ.V I (ρ.part I) ⊓ E J) ≤ UJ :=
    L.U_mono R hR _ _ (inf_le_inf_right _ (hVX.trans hXW))
  have hY2 : L.U R (τ.V I (ρ.part I) ⊓ E J) ≤ X :=
    (L.U_le R hR _).trans (inf_le_left.trans hVX)
  have hY3 : L.U R (τ.V I (ρ.part I) ⊓ E J) ⊓ orth UJ = ⊥ := by
    rw [eq_bot_iff, ← orth_inf_self UJ]
    exact inf_le_inf_right _ hY1
  have hd1 := dim_le_drop hY2 hY3
  have hd2 : drop X UJ ≤ ∑ ℓ ∈ Iᶜ, drop (Vs ℓ) UJ := drop_finsup _ _ _
  have hd3 : ((∑ ℓ ∈ Iᶜ, drop (Vs ℓ) UJ : ℕ) : ℝ) ≤ ∑ ℓ ∈ Iᶜ, θ := by
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro ℓ hℓ
    exact hI ℓ (Finset.mem_compl.1 hℓ)
  have hd4 : ∑ ℓ ∈ Iᶜ, θ ≤ k * θ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hθ
    have : (Iᶜ).card ≤ k := by simpa using Finset.card_le_univ (Iᶜ)
    exact_mod_cast this
  have h5 : (dim (L.U R (τ.V I (ρ.part I) ⊓ E J)) : ℝ) ≤ ((∑ ℓ ∈ Iᶜ, drop (Vs ℓ) UJ : ℕ) : ℝ) := by
    exact_mod_cast hd1.trans hd2
  linarith

end LocalCount.Level
