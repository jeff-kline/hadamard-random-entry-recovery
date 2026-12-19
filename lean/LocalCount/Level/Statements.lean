import LocalCount.Level.Defs
import LocalCount.Level.Proofs.Fibres
import LocalCount.Level.Proofs.Minimax
import LocalCount.Level.Proofs.Rank
import LocalCount.Level.Proofs.Anchors

/-!
# Pinned statements, tiers L2–L3 (milestone L0: statements only)

Paper items: Lemma 2.5 (fibres), Lemma 2.9 (rank under coordinate extension), Lemma 2.10 (anchors
under a fixed law), Lemma 3.2 (entropy experiment), Lemma 3.3 (the law), Proposition 3.1 (one
level). Everything is relative to a `LatticeFacts` instance `L` (Blackthorn's Section 2 results as
hypotheses).

Parameters of Proposition 3.1, as in the paper: `w = k u`, `a = log(e m / w)`, `R = 2a²`,
`ε = a⁻⁶`, `c = ⌊e^{a/2}⌋`, `β = a⁻³`, `d₀ = k m^{4/5}`, `P = H_{kc}(𝒞)`; a set `J` is permitted if
`|J| ≤ 3 c w e^{a/4}`.

Scope notes (from the L0b fidelity audit):
* `rank_coord_ext` (Lemma 2.9) is proved modulo the field `LatticeFacts.ldet_coord`, which is the main
  lattice step of the paper's own proof of Lemma 2.9; `LatticeFacts.quot_count` is the paper's own
  Lemma 2.4 (deduced in the paper from Blackthorn's Proposition 2.3 and Lemma 2.3(c)). Any claim that
  these lemmas are formalized must say "modulo" these fields until they are derived.
* The existential constants of `entropy_experiment` and `one_level` may depend on `L`; in the intended
  instance only through `m0` and `Cnu`.
* `law_exists` is pure finite game theory and needs no `a ≥ a₀`, `u ≥ m^{9/10}` or `𝒞 ⊆ 𝒦` hypothesis.
* In `one_level` the law may formally read entries of `aS` outside `S`; this is harmless because `K`
  reads only rows in `S`, so the statement is equivalent to the paper's.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

variable (L : LatticeFacts)

/-- **Lemma 2.5 (fibres).** If the pairwise differences of a finite set `F ⊆ ℤ^m` lie in a subspace
of dimension `r` and all entries are at most `b` in absolute value, then `|F| ≤ (2b+1)^r`. -/
theorem fibres {m : ℕ} (F : Finset (IVec m)) (X : Sub m) (b : ℕ)
    (hdiff : ∀ y ∈ F, ∀ y' ∈ F, toVec y - toVec y' ∈ X) (hbox : F ⊆ box m b) :
    F.card ≤ (2 * b + 1) ^ dim X := by
  exact Proofs.fibres_aux F X b hdiff hbox

/-- **Lemma 2.9 (rank under coordinate extension).** Let `R > 1`, `V` rational, `J ⊆ K ⊆ [m]`
with `|K \ J| ≤ w`, and `dim U_R(V ∩ E_J) ≤ d₀`. Then `dim U_{√R}(V ∩ E_K) ≤ 2(w + d₀)`. -/
theorem rank_coord_ext {m : ℕ} {R : ℝ} (hR : 1 < R) (V : Sub m) {J K : Finset (Fin m)}
    (hJK : J ⊆ K) {w d₀ : ℕ} (hw : (K \ J).card ≤ w) (hd : dim (L.U R (V ⊓ E J)) ≤ d₀) :
    dim (L.U (Real.sqrt R) (V ⊓ E K)) ≤ 2 * (w + d₀) := by
  exact Proofs.rank_coord_ext_aux L hR V hJK hw hd

/-- **Lemma 2.10 (anchors under a fixed law).** For `m ≥ 2`, `2 ≤ R ≤ 2 log²(3m)`, any law `μ`
and `0 < ε < 1`, an `(R, μ, ε)`-round from any `S₀` adds at most
`ε⁻¹ 𝔼_μ|J| (10 log R / log m + 1/⌊m^{1/10}⌋)` rows. -/
theorem anchors_fixed_law {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR2 : 2 ≤ R)
    (hRm : R ≤ 2 * Real.log (3 * m) ^ 2) (μ : Law m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S₀ : Finset (Fin t)) :
    ((round L a R μ ε S₀ \ S₀).card : ℝ) ≤
      ε⁻¹ * μ.meanCard *
        (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) := by
  exact Proofs.anchors_aux L hm a hR2 μ hε0 S₀

/-- A finitely supported probability distribution on types. -/
structure TypeDist {m : ℕ} (Z : Finset (IVec m)) (k u : ℕ) where
  supp : Finset (TypeT Z k u)
  wt : TypeT Z k u → ℝ
  nonneg : ∀ τ, 0 ≤ wt τ
  sum_one : ∑ τ ∈ supp, wt τ = 1

/-- **Lemma 3.2 (entropy experiment).** There are absolute constants `a₀` and `C₃` such that, in
the row problem with `u ≥ m^{9/10}`, `k ≥ 1` and `a = log(em/(ku)) ≥ a₀`, for every list system `𝒞`
(`𝒞_i ⊆ 𝒦_i(S)` for the anchor rows `a_S`)
and every distribution `ν` on types with `ℙ_{T∼ν}(T bad on J) ≤ β` for every permitted `J`,
`𝔼_{T∼ν} r(T) ≤ (1 + C₃ a^{-1/3}) P + C₃ a^{-1/3}` with `P = H_{kc}(𝒞)`. -/
theorem entropy_experiment :
    ∃ a₀ C₃ : ℝ, ∀ (m t : ℕ) (P : RowProblem m t) (S : Finset (Fin t)) (aS : Fin t → IVec m)
      (C : Fin t → Finset (IVec m)), (∀ i, i ∉ S → C i ⊆ K P aS S i) → ∀ (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let β : ℝ := a ^ (-(3 : ℝ))
      let d₀ : ℝ := k * (m : ℝ) ^ ((4 : ℝ) / 5)
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ ν : TypeDist (Zset P S C) k P.u,
        (∀ J : Finset (Fin m), (J.card : ℝ) ≤ 3 * c * w * Real.exp (a / 4) →
          (∑ τ ∈ ν.supp, if τ.Good L R β d₀ J then 0 else ν.wt τ) ≤ β) →
        (∑ τ ∈ ν.supp, ν.wt τ * τ.rate) ≤
          (1 + C₃ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) + C₃ * a ^ (-(1 : ℝ) / 3) := by
  sorry

/-- **Lemma 3.3 (the law)**, from the conclusion of Lemma 3.2. Fix the data of Proposition 3.1 and
suppose the conclusion of Lemma 3.2 holds with constant `C₃` for these data. Let `C₁ = C₃ + 1` and
`Θ = (1 + C₁ a^{-1/3}) P + C₁ a^{-1/3}`. Then there is a law `μ` on permitted sets such that every
type of rate above `Θ` is bad on `J ∼ μ` with probability greater than `β`. The law depends only on
the listed data (it is chosen before any realization is considered). -/
theorem law_exists {m t : ℕ} (P : RowProblem m t) (S : Finset (Fin t))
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


/-- **Proposition 3.1 (one level).** There are absolute constants `a₀ ≥ 3` and `C₂` such that:
in the row problem let `u ≥ m^{9/10}`, `k ≥ 1`, `w = ku`, `a = log(em/w) ≥ a₀`, `R = 2a²`, `ε = a⁻⁶`,
`c = ⌊e^{a/2}⌋`. For every anchor set `S`, anchor rows `a_S` and list system `𝒞` with
`𝒞_i ⊆ 𝒦_i(S)`, there is a law `μ` with `𝔼_μ|J| ≤ 3 e m e^{-a/4}` (depending only on these data)
such that for every realization `A` whose rows on `S` are `a_S`: the `(R, μ, ε)`-round from `S`
ends at some `S'` with `|S' \ S| ≤ C₂ m a⁻⁴ / log m`; `a_i ∈ 𝒞'_i` whenever `a_i ∈ 𝒞_i`
(`i ∉ S'`); and `H_k(𝒞') ≤ (1 + C₂ a^{-1/3}) H_{kc}(𝒞) + C₂ a^{-1/3}`. -/
theorem one_level :
    ∃ a₀ C₂ : ℝ, 3 ≤ a₀ ∧ ∀ (m t : ℕ) (P : RowProblem m t) (k : ℕ), 1 ≤ k →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u →
      let w : ℝ := k * P.u
      let a : ℝ := Real.log (Real.exp 1 * m / w)
      a₀ ≤ a →
      let R : ℝ := 2 * a ^ 2
      let ε : ℝ := a ^ (-(6 : ℝ))
      let c : ℕ := ⌊Real.exp (a / 2)⌋₊
      ∀ (S : Finset (Fin t)) (aS : Fin t → IVec m) (C : Fin t → Finset (IVec m)),
        (∀ i, i ∉ S → C i ⊆ K P aS S i) →
        ∃ μ : Law m, μ.meanCard ≤ 3 * Real.exp 1 * m * Real.exp (-(a / 4)) ∧
          ∀ A : Fin t → IVec m, IsRealization P A → (∀ j ∈ S, A j = aS j) →
            let S' := round L A R μ ε S
            let C' := outLists L P A R μ ε S' C
            ((S' \ S).card : ℝ) ≤ C₂ * m * a ^ (-(4 : ℝ)) / Real.log m ∧
            (∀ i, i ∉ S' → A i ∈ C i → A i ∈ C' i) ∧
            Hk P S' C' k ≤ (1 + C₂ * a ^ (-(1 : ℝ) / 3)) * Hk P S C (k * c) +
              C₂ * a ^ (-(1 : ℝ) / 3) := by
  sorry

end LocalCount.Level
