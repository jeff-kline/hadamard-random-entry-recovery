# Round 14 report (Lean prover, target L3)

CI runs used: 2 of 14. Run 50524015633 failed (one error: decidability-instance mismatch in `prob_pi`, Bundle.lean:59).
Run 50525280070 is green (commit "Round 14: fix prob_pi decidability").

## New files (all under lean/LocalCount/Level/, imported from LocalCount.lean, audited in LocalCountAudit.lean)
- `EntropyAlgebra.lean` (imports Mathlib only): real-variable algebra. `Alg.final_alg`, term bounds `Alg.T2`..`Alg.T8`, `Alg.hLw_alg`, `Alg.x_facts`, `Alg.log_div_sqrt_le`.
- `Bundle.lean`: `Experiment.condEnt_Y_eq` (H(Y|T) = c * sum nu(tau) log|tau|), `IofG` (witness by choice), `good_data`, `prob_pi`, `Ω0_ext`, and `Experiment.bundle_bound` (costs 1-8 summed). Discharged here: `hpiv` (from `card_pivots_le` + `rank_coord_ext`, n = 2(w+floor d0)), `hdel` (c p_j <= delta rho0 off D, delta = rho0 = e^{-a/8}), `hperm`, `hI`, `hdim`, cost3/cost6 inputs.
- `EntropyExperimentProof.lean`: `entropy_experiment_proved`, with the identical statement text to the pinned theorem, plus `entropy_experiment_agrees : @entropy_experiment = @entropy_experiment_proved := rfl` (compiles, so the types are defeq).

## Axioms (from CI log)
`final_alg`, `T2`-`T8`, `hLw_alg`, `condEnt_Y_eq`, `bundle_bound`, `entropy_experiment_proved`: all `[propext, Classical.choice, Quot.sound]`.
`entropy_experiment_agrees` is not audited (depends on the pinned theorem, which still uses sorry).

## Pinned theorem not delegated: import cycle
`TypeDist` is defined in the pinned `Level/Statements.lean`, and `Experiment.lean` (hence all Cost*/Bundle) imports it. A one-line delegation in Statements would create a cycle, so `Level/Statements.lean` is UNCHANGED. Merge step: move `TypeDist` into a pinned-allowed earlier file (or restructure Statements to import the proof), then replace the sorry of `entropy_experiment` by `entropy_experiment_proved`.

## Paper vs Lean (vacuity check)
Parameters as in the pinned statement: bad = not Good; Iof any witness (epsilon); Uf = L.U sqrt R; D = Dset nu (e^{-a/4}/c); rho0 = e^{-a/8}; lambda = log a; s = 3(1+L/w)/sqrt a (always positive, so no L = 0 case). Thresholds a0 = 12 + 8 C5^3 and C3 = 2 C5 with C5 = K + 18, K = 374 + 4 c1 come out as the existential constants. No undischargeable hypothesis found; the only hypotheses of `entropy_experiment_proved` are those of the pinned statement (L : LatticeFacts as section variable, hC, hu, hnu). The `L : LatticeFacts` fields supply `rank_coord_ext` and `L.U`; their own status is unchanged from earlier rounds.

## Remaining work
Resolve the TypeDist cycle and delegate (above). Non-module-system and `push_neg` deprecation warnings only.
