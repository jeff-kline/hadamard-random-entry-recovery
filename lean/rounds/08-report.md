# Round 8 (M3b): adaptive_identification proved

Status: DONE. `LocalCount.Adaptive.adaptive_identification` is proved with axioms [propext, Classical.choice, Quot.sound] only. Green run 50463893797 (branch `lean`): build, axiom print and placeholder check all succeeded. CI runs used: 8 of 14 (plus one rerun of a run killed by "No space left on device"), plus the run for this report.

## Files (all new files free of sorry/admit/native_decide/axiom)

- Adaptive/Numeric.lean: `Aux S` (parameter facts: eps_pos, q_lt, q_le_div, eps0, eps_le, eps_succ, lamDelta, Hlow), real-cost `SvR` (mono, of_empty, done, ask), geometric-sum and log bounds (`tlog`, `sq_le_pow`, `rounds_real`, `sum_q_bound`).
- Adaptive/State2.lean: `St2` (adds Pk, Bk, ghost counter cc), `cntf`, `Lay`, `Ext`, `Inv2`, `afterA2/B2/C2`, cost potential `ch` and `Mt = 578 lam ell`, `initSt2`.
- Adaptive/Step.lean: `step_b` (steps (a)+(b) for layers j < jstar preserve Inv2 via `potential_step`, `loop_exists'`, `extend`, `bound_W`) and `step_sat` (saturated layer jstar, then next phase).
- Adaptive/Cost.lean: `layer_goal2`, `phase_goal2` and
  `identify_cost (S : Setting ι) (hS : Aux S) : ∃ T, ∀ x ∈ S.X, T.result x = x ∧ (T.cost x : ℝ) ≤ 594 * S.lam * card ι ∧ T.rounds x ≤ (S.H+1)^2`.
- Adaptive/Final.lean: `aux_concrete`, `exists_dmin` (true minimum distance via `Nat.find`), `lam_dmin`, and `adaptive_identification_main` with exactly the pinned statement (K = 1188).
- Adaptive.lean: `adaptive_identification` body is `exact adaptive_identification_main` (plus import of Final). LocalCountAudit.lean: audit lines for step_b, step_sat, identify_cost.
- .github/workflows/lean.yml: added a "Free disk space" step; the runner ran out of disk while writing the last modules.

## Nothing false or vacuous found

Statements were not weakened. `Aux` is satisfied by `concrete` under the stated hypotheses (checked in `aux_concrete`); the p > 1/2 case asks every coordinate.

## Remaining sorryAx elsewhere (not in this round's scope)

rank_coord_ext, anchors_fixed_law, entropy_experiment, one_level, local_count (unchanged).

## Errors fixed along the way

State2 `sdiff_disjoint` direction; Step `Finset.range_add_one`, `Nat.add_sub_cancel` -> omega, `step_sat` signature (j = jstar hypothesis); Cost redundant trailing tactics; Final `exists_dmin` timeout replaced by `Nat.find`; CI disk space.
