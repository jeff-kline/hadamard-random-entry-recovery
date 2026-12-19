# Round 5 report: M2 (Lemma 7.1, finite form)

All three targets are sorry-free on green run 50452757195 (`#print axioms`: `propext, Classical.choice, Quot.sound` for each). No statement or definition outside the new files was changed; `LocalCount.lean` gained two imports and `LocalCountAudit.lean` three `#print axioms` lines. New files import `Adaptive.Defs` (not `Adaptive`).

| Target | Declaration | File | Status |
|--------|-------------|------|--------|
| M2a | `averaging` | `Adaptive/Averaging.lean` | proved |
| M2c | `walk_log_bound` | `Adaptive/Averaging.lean` | proved |
| M2b | `walk_weight_sum_le` (with `walk_sum_le`, `card_monotone_le`, `isWalk_snoc`, `stepSum_snoc`, `geom_half`) | `Adaptive/Walks.lean` | proved |

## Exact statements (namespace `LocalCount.Adaptive`)

M2a (`[DecidableEq ι]`; `hq0` is unused, kept to match the paper's `0 < q`):

    theorem averaging {ι κ : Type*} [DecidableEq ι] (B : Finset ι) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
        (W : Finset κ) (w : κ → ℝ) (hw : ∀ ω ∈ W, 0 ≤ w ω) (U : κ → Finset ι)
        (hU : ∀ ω ∈ W, U ω ⊆ B) :
        ∃ P : Finset ι, P ⊆ B ∧ P.card = ⌈q * (B.card : ℝ)⌉₊ ∧
          ∑ ω ∈ W, (if Disjoint P (U ω) then w ω * Real.exp (q * ((U ω).card : ℝ)) else 0)
            ≤ ∑ ω ∈ W, w ω

No integrality assumption on `q |B|`; `B = ∅` is handled.

M2c:

    theorem walk_log_bound {r q lam D : ℝ} {T t0 : ℕ} (hr : 0 < r) (u w : ℕ → ℝ)
        (hw0 : w 0 = r⁻¹ * (1 / 2 : ℝ) ^ T * Real.exp (-(2 * lam * D)))
        (hstep : ∀ t, t < t0 → w (t + 1) = w t * Real.exp (q * u (t + 1)))
        (hfin : w t0 ≤ 1 / 2) :
        q * ∑ t ∈ range t0, u (t + 1) ≤ 2 * lam * D + T * Real.log 2 + Real.log r

Intended use: `r = |R|`, `D = Σ_e |D_e|`, `u (t+1) = |U_{t+1}(ω)|` (times indexed from 1), `w` the weights of one labelled walk `ω` along a branch where every indicator was 1.

M2b (`variable {X : Type} [Fintype X] [DecidableEq X]`, `open Classical` in the file):

    def IsWalk (R : Finset X) {s : ℕ} (x : Fin (s + 1) → X) : Prop :=
      x 0 ∈ R ∧ ∀ i : Fin s, x i.castSucc ≠ x i.succ
    def stepSum (a : X → X → ℝ) {s : ℕ} (x : Fin (s + 1) → X) : ℝ :=
      ∑ i : Fin s, a (x i.castSucc) (x i.succ)

    theorem walk_weight_sum_le (a : X → X → ℝ) (lam : ℝ)
        (h : ∀ x : X, ∑ y ∈ univ.erase x, Real.exp (-(lam * a x y)) ≤ 1 / 2)
        (R : Finset X) (hR : R.Nonempty) {T : ℕ} (hT : 1 ≤ T) (L : ℕ) :
        ∑ s ∈ Finset.Icc 1 L, ∑ x : Fin (s + 1) → X, ∑ τ : Fin s → Fin T,
          (if IsWalk R x ∧ Monotone τ then
            (R.card : ℝ)⁻¹ * (1 / 2 : ℝ) ^ T * Real.exp (-(2 * lam * stepSum a x)) else 0)
          ≤ 1 / 2

Paper correspondence: `a x y = |D(x,y)|` (any real function works), `h` is (eq:lam) with `λ` arbitrary real, labelled walks are `(x : Fin (s+1) → X, τ : Fin s → Fin T)` with `τ` monotone (deadlines in `Fin T` are 0-based, so paper deadline `t_e = τ e + 1`), `w_0` as in the proof of Lemma 7.1. Walk lengths `1..L` are summed (paper: all `s ≥ 1`). Helper: `card_monotone_le : #{τ : Fin s → Fin T | Monotone τ} ≤ 2^(s+T-1)` for `1 ≤ T` (injection `τ ↦ {τ i + i}` into `powerset (range (s+T-1))`); `walk_sum_le`: `Σ_x [IsWalk R x] exp(-(2 lam stepSum a x)) ≤ |R| (1/4)^s` by induction with `Fin.snoc`.

## Routes

* M2a: average `F(P)` over `powersetCard k B`, swap sums, `#{P : Disjoint P U} = choose (b-u) k` (via `powersetCard k (B \ U)`), then the existing `L1.choose_bound` (hypergeometric bound, from `Recovery.lean`) with `q b ≤ k`; pigeonhole on the average via `sum_lt_sum_of_nonempty`.
* M2c: induction gives `w m = w 0 * exp(q Σ_{t<m} u(t+1))`, then log of `w t0 ≤ 1/2`; the extra `-log 2` is dropped.
* M2b: as above; final sum `Σ_{s=1}^L (1/2)(1/2)^s = (1/2)(1 - 2^{-L}) ≤ 1/2`.

## For M3

* The M2b sum is over `Fin`-tuples; M3 must map each concrete walk (with indices `1..s`, deadlines `t_e`) to `(x, τ)` with `τ e = t_e - 1`, and `IsWalk` requires `x i ≠ x (i+1)`.
* `if` conditions use `open Classical` in `Walks.lean`; a user file should also `open Classical` or use `convert`.
* The paper writes "weights at time t" over a fixed family `W` of labelled walks; `averaging` takes any `Finset κ` and weights, so the family can be `univ.filter (IsWalk R ∧ Monotone)` of `Σ s, (Fin (s+1) → X) × (Fin s → Fin T)`, or any finite type.

## Statements believed false or vacuous

None found. M2b needs `T ≥ 1` (as in the paper) and `R` nonempty.

## CI runs

| Run id | Content | Duration | Outcome |
|--------|---------|----------|---------|
| 50452191377 | M2a, M2c, M2b first draft | 4m26s | failure: `Walks.lean` simp loops (`Fin.succ_castSucc`), `sum_erase` rewrite, one `simp` no-progress |
| 50452757195 | repairs | 4m50s | success |
