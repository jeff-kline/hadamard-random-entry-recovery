# L4 packages B and C: report

Branch `l4`. Result: `LocalCount.L4.rows_of_lattice` is proved, conditional on the one-level
inequality (Proposition 3.1) and nothing else. Final green CI run: **50529478387**.

## Main statement

```
theorem rows_of_lattice (L : Level.LatticeFacts) (hOL : OneLevelStatement L) :
    ∃ B : ℝ, 1 ≤ B ∧ RowsBound B
```

`OneLevelStatement L` (in `L4/OneLevelHyp.lean`) is a verbatim copy of the body of
`Level.one_level` with `L` explicit; `oneLevel_iff` (by `Iff.rfl`) unpacks it to
`∃ a₀ C₂, 3 ≤ a₀ ∧ OLBody L a₀ C₂`. `L4/OneLevelAdapter.lean` has
`oneLevel_holds (L) : OneLevelStatement L := Level.one_level L`; it is the only declaration whose
axiom list contains `sorryAx` (inherited from the unfinished `one_level`). It is imported by no
strict closure (`sh scripts/closure.sh LocalCount.L4.Rows` shows no `Statements` or Adapter).

`#print axioms` for every other new main lemma: `[propext, Classical.choice, Quot.sound]`
(run 9): `retain_step, level_step, exists_sched, sum_rpow_neg_le, chain_final, tele_sum_le, a_step,
Hk_le_l1, logc_list_le, chain_levels, open_step, Hk_open_le, run_stages, logc_F_le, levels_core,
low_stage, high_stage, rows_small_u, rows_init_bound, OLBody_max, low_phase, high_phase, rows_core,
rows_large, bounded_range, rows_of_lattice`.

## Module map (all `lean/LocalCount/L4/`)

| Module | Content |
|---|---|
| OneLevelHyp, OneLevelAdapter | hypothesis form of `one_level`; adapter |
| Retain | `retain_step`: largest-fibre retention, cost `t log 2 + |S'\S| B` |
| State | stage state `St`, invariant `St.Inv`, `level_step` (one application of `one_level`) |
| Sched, SchedSeq | scalar lemmas (geometric sums, `∑ a_i^{-p}`, product bound, telescoping `∑(1+j)2^{-j} ≤ 4`), multiplier sequence `kseq`, `exists_sched` |
| DenseL1 | `Hk_le_l1` (`H_k ≤ log 3 + a`), `logc_list_le` (`log|C_i| ≤ u H_1`) |
| Chain | `chain_levels`: reverse-order recursion over the levels |
| Open, DenseOpen | `open_step` (point-mass law opening round), `Hk_open_le` (dense sums after an opening) |
| Stage | `run_stages`, `logc_F_le`, `initState` (+ invariant and rate) |
| LevelsCore | `levels_core`: levels with threshold `T`, output `H_1 ≤ 2 H_{k_s} + 2X`, `X ≤ 1/2` |
| LowStage, HighStage | `low_stage`, `high_stage` |
| OLMono | `OLBody_max`: replaces `C₂` by `max C₂ 0` |
| LowPhase, HighPhase | `low_phase` (`r = 2^J..2`), `high_phase` (`r = 1..2^J`, opening `R = 2r²`, `T = D r³`) |
| Asympt | `log_pow_le_rpow` |
| RowsSmall | `rows_init_bound`, `rows_small_u` (`u < m^{9/10}`: `≤ 23 m^{39/20}`) |
| RowsCore | `rows_core`: composition of the two phases |
| Rows | constants, eventual conditions, `rows_large`, `bounded_range`, `rows_of_lattice` |

## CI runs (budget used: 10 dispatches of 14)

| Run | Outcome |
|---|---|
| 50520258876 | OneLevelHyp, OneLevelAdapter, Retain, Sched built; State failed (`round` ambiguous with `_root_.round`) |
| 50521340973 | State built; Open failed (rewrite motive), DenseL1 failed (`natAbs` cast) |
| 50522594500 | Open, DenseL1, SchedSeq built; Chain failed (cost accounting by `linarith`), DenseOpen failed (`box` ambiguous) |
| 50523884599 | Chain, DenseOpen, OLMono built; Stage failed (`simp` on `initState`) |
| 50525252177 | **green**: Stage, RowsSmall, LevelsCore, LowStage, HighStage built |
| 50526681175, 50528038616 | cancelled by me (a stale or unpushed commit) |
| 50526782809 | Asympt, LowPhase, HighPhase built; RowsCore hit the heartbeat limit |
| 50528071451 | RowsCore built; Rows failed (two `le_max` chains, missing `variable`) |
| 50529478387 | **green**, whole `LocalCount` target; the `Print axioms` step lists the lines above |

"Built LocalCount.L4.*" lines of run 50529478387: Fibre, Sched, RecArith, Asympt, OneLevelHyp,
Contracts, Retain, Combine, Perm, State, Strip, Open, DenseL1, SchedSeq, OneLevelAdapter, Rec,
Chain, DenseOpen, Dense, OLMono, Stage, RowsSmall, LevelsCore, LowStage, HighStage, LowPhase,
HighPhase, RowsCore, Rows.

No stall: no declaration failed three times in a row.

## Deviations from the row plan and the pinned interfaces

1. `OneLevelStatement` takes `L` explicitly (the pinned theorem has `variable (L)`).
2. `OLBody` does not give `C₂ ≥ 0`; the proof replaces `C₂` by `max C₂ 0` (`OLBody_max`).
3. Output of each level phase is `H_1 ≤ 2 H_{k_s} + 2X` with `X ≤ 1/2`, not `+1`; the high stages use
   the smaller `X = O(1/r)` to reach rate `O(1/r)`.
4. Thresholds are chosen before the realization and before `P`: `D`, `K` (constants from `L`, `a₀`,
   `C₂`), `M` (an eventual bound on `m`) in `exists_consts`, `eventual_conds`, `rows_large`.
   The `m^{9/10}` absorption and the bounded-`m` case use explicit `M`.
5. The number of levels per stage is `s ≤ log m` (from `kseq_prop`), a sharper form of the plan's "O(ℓ)".
6. The level cost of every stage is `(log m)(t log 2)` (high stages `(log m + 1)(t log 2)`); the sum over
   `2J+1 ≤ 2 log m + 1` stages is at most `5 (log m)² m ≤ m u / log m`, using `u ≥ m^{9/10}` and
   `6 (log m)³ ≤ m^{9/10}` (eventually). So the large range gives `log |F| ≤ B m u / log m`
   with no `m^{39/20}` term; that term enters only for `u < m^{9/10}` and bounded `m`.
7. Examiner errata applied: first high stage uses the starting rate `2K` (a constant), the
   `m^{9/10}` absorption is stated for large `m`, and the entropy constant is `3e` (so `H_k ≤ a + log 3`).

## Gaps found

No gap in the plan or paper beyond items 1 to 3 above. The one remaining dependency is the
one-level inequality itself (`oneLevel_holds`), still being finished elsewhere.
