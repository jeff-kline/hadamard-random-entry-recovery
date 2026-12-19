# Round 6 report: M3a (strategy correctness and rounds bound)

Sorry-free on green run 50455499744 (`#print axioms`: `propext, Classical.choice, Quot.sound` for `identify` and `identify_concrete`). No existing statement or definition was changed. New files: `Adaptive/Strategy.lean`, `Adaptive/Concrete.lean` (imports added to `LocalCount.lean`, `#print axioms` lines to `LocalCountAudit.lean`). They import `Adaptive.Defs`, `Combinators`, `Averaging`, never `Adaptive`.

## Deliverable statement (namespace `LocalCount.Adaptive`, `Concrete.lean`)

    theorem identify_concrete (X : Finset (ι → Bool)) (lam : ℝ) (Δ : ℕ) (hlam : 0 < lam)
        (hΔ : 1 ≤ Δ) (hmin : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y)
        (hX : ∀ x ∈ X, ∑ y ∈ X.erase x, Real.exp (-(lam * (hammingDist x y : ℝ))) ≤ 1 / 2) :
        ∃ T : Strategy ι, ∀ x ∈ X, T.result x = x ∧
          T.cost x ≤ Fintype.card ι * (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 ∧
          T.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2

(`[Fintype ι] [DecidableEq ι]`.) The cost conjunct is the crude `ℓ` per round. The hypothesis is the λ-form (6); M4 converts `(1-p)^d = exp(-λ d)`, `λ = -log(1-p)`. Not used: `λ ≤ log 2`, `|X| ≥ 2`.

General form in `Strategy.lean`: `identify (S : Setting ι) : ∃ T, ∀ x ∈ S.X, T.result x = x ∧ T.cost x ≤ ℓ (S.H+1)^2 ∧ T.rounds x ≤ (S.H+1)^2`. `Setting` bundles `X, lam, Δ, eps, q, jstar, H` with hypotheses: `lam > 0`, (6), `Δ ≥ 1`, minimum distance, `eps ≥ 0`, `Σ_{j<m} eps j ≤ 1/16`, `0 < q j ≤ 1`, `q jstar = 1`, `ℓ/2^H < Δ`. `Concrete.lean` instantiates `eps j = 1/(32(j+1)^2)`, `q j = min 1 (16 lam / eps j)`, `jstar = Nat.find` (least `j` with `q j = 1`, existence proved), `H = Nat.log 2 (ℓ/Δ) + 1`.

## State design (for M3b)

    structure St (ι) where
      V : Finset (ι → Bool)      -- version space
      A : ℕ → Finset ι           -- A_j
      Bl : ℕ → Finset ι          -- union of blocks presented to layer j
      Pq : ℕ → Finset ι          -- union of sets P queried by layer j
      Rt : ℕ → Finset (ι → Bool) -- root set of layer j (V when layer j started: set at phase i = j, in afterA)
      Qd : Finset ι              -- all queried cells

`Inv S i j σ` (phase `i`, about to run layer `j`): `V ⊆ X`; members of `V` agree on `Qd`; `A 0 = univ`; `A (m+1) ⊆ A m`; `Bl m ⊆ A m`; `Pq m ⊆ Bl m`; `Pq m ⊆ Qd`; `Pq jstar = Bl jstar`; `diam V ≤ ρ_i`; and for `m < j, m < jstar`: `|D(y,y') ∩ (A m \ A (m+1))| ≤ 2 eps m ρ_i` on `V` (pairwise form, no pivot; M3b should add the pivot `x_{j,i}` and trigger list `Y_t` as extra ghost fields or a stronger `done`). Transitions: `afterA` (step (a): query `P ⊆ A j \ Bl j`, filter `V`, `Bl j := A j`, `Pq j ∪= P`, `Rt`), `afterB` (step (b): `A (j+1) := A'`), `afterC` (step (c): query `Q`, filter `V`). Each has an invariant-preservation lemma (`afterA_inv`, `afterB_inv`, `afterC_inv`); `inv_next` moves to phase `i+1`.

Induction: `layer_goal` (by remaining layers, with continuation `K` for phase `i+1`), `phase_goal` (downward over phases), budgets via `Sv V T r := Solves V T (ℓ r) r` and `Setting.rb i = Σ_{k ∈ Ico i H} (k+2)`; `rb 0 ≤ (H+1)^2`.

## Lemmas ready for M3b

* `ball_card`: `V ⊆ X`, diameter `≤ ρ` implies `|V| ≤ exp(λρ)` (only uses (6)).
* `step_c`: the counting argument for (c): hitting set `Q ⊆ ...` of size `≤ ⌈12 λ |A|⌉₊` meeting `D(y,y')` for far pairs; it reuses `averaging` with `q = 12λ` (case `12λ > 1`: `Q = A`). The strategy uses this `Q`, so the bound `|Q| ≤ ⌈12 λ |A_{i+1}|⌉₊` is available in the proof; M3b must keep it in the cost data (currently dropped, as cost is `ℓ` per round).
* `loop_exists`: step (b) loop existence (terminates since each addition adds at least one coordinate); it produces no trigger list yet.
* In step (a) `averaging` is applied with `W = ∅` to get `P ⊆ A j \ Bl j`, `|P| = ⌈q_j |B|⌉₊`; for `j = jstar`, `q = 1` forces `P = B`. M3b replaces `W` by the walk family.

## Notes

* Step (c) was proved with the counting argument as requested (the shortcut `Q = A_{i+1}` would suffice for correctness only).
* When `ρ_i ≤ 0` (i.e. `ℓ = 0`) step (c) is skipped (no far pairs); the budget is still met.
* Nothing false or vacuous found.

## CI runs

| Run id | Content | Duration | Outcome |
|--------|---------|----------|---------|
| 50454206845 | `Strategy.lean` draft | 5m08s | failure: heartbeat timeout in `step_c` (`single_le_sum` with explicit ite), `subst` direction (`j`/`i` eliminated), wrong budget `+1`, dependent `rw` |
| 50454924440 | repairs | 4m19s | success |
| 50455499744 | `Concrete.lean` | 4m56s | success |
