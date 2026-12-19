import LocalCount.Level.Defs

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
  sorry

/-- **Lemma 2.9 (rank under coordinate extension).** Let `R > 1`, `V` rational, `J ⊆ K ⊆ [m]`
with `|K \ J| ≤ w`, and `dim U_R(V ∩ E_J) ≤ d₀`. Then `dim U_{√R}(V ∩ E_K) ≤ 2(w + d₀)`. -/
theorem rank_coord_ext {m : ℕ} {R : ℝ} (hR : 1 < R) (V : Sub m) {J K : Finset (Fin m)}
    (hJK : J ⊆ K) {w d₀ : ℕ} (hw : (K \ J).card ≤ w) (hd : dim (L.U R (V ⊓ E J)) ≤ d₀) :
    dim (L.U (Real.sqrt R) (V ⊓ E K)) ≤ 2 * (w + d₀) := by
  sorry

/-- **Lemma 2.10 (anchors under a fixed law).** For `m ≥ 2`, `2 ≤ R ≤ 2 log²(3m)`, any law `μ`
and `0 < ε < 1`, an `(R, μ, ε)`-round from any `S₀` adds at most
`ε⁻¹ 𝔼_μ|J| (10 log R / log m + 1/⌊m^{1/10}⌋)` rows. -/
theorem anchors_fixed_law {m t : ℕ} (hm : 2 ≤ m) (a : Fin t → IVec m) {R : ℝ} (hR2 : 2 ≤ R)
    (hRm : R ≤ 2 * Real.log (3 * m) ^ 2) (μ : Law m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (S₀ : Finset (Fin t)) :
    ((round L a R μ ε S₀ \ S₀).card : ℝ) ≤
      ε⁻¹ * μ.meanCard *
        (10 * Real.log R / Real.log m + 1 / (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ)) := by
  sorry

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
  sorry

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
