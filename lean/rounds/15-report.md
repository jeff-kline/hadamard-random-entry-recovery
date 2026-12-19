# Round 15 report (Sonnet)

CI runs used: 3 of 14. 50527398874 (Task 1, success), 50529181023 (E6 steps 1-2, failed: missing `variable (L)`), 50530855445 (success).

## Task 1: import cycle broken
- New `Level/TypeDist.lean` (TypeDist verbatim) and `Level/StatementsCompat.lean` (`fibres_c`, `rank_coord_ext_c`: same statements as the pinned `fibres`/`rank_coord_ext`, proved by `Proofs.*_aux`; used instead of rewriting goals in CostM8/Bundle).
- Experiment.lean imports TypeDist + StatementsCompat instead of Statements; CostM8 uses `fibres_c`, Bundle uses `rank_coord_ext_c`; `entropy_experiment_agrees` deleted.
- Axioms (CI): entropy_experiment and law_exists: [propext, Classical.choice, Quot.sound]. sorryAx only in one_level and local_count.

Statements.lean diff: (a) TypeDist block deleted; (b) two imports added after `Proofs.Anchors`: `LocalCount.Level.TypeDist`, `LocalCount.Level.EntropyExperimentProof`; (c) `sorry` of entropy_experiment replaced by `exact entropy_experiment_proved L`. Statement text unchanged.

## E6 (one_level): steps proved (all axioms standard)
- `Level/OneLevelLaw.lean`: `Law.meanCard_le`, `permitted_le` (3 c w e^{a/4} <= 3 e m e^{-a/4}), `level_law_exists` (constants a0, C3; law mu with meanCard <= 3 e m e^{-a/4} and every type of rate > Theta bad with prob > beta).
- `Level/OneLevelRound.lean`: `round_bad_empty` (round ends at a fixed point), `Law.prob_add_not`, `anchor_mem_outLists` (a_i in C_i, i not in S' => a_i in C'_i).

## Remaining for one_level (not delegated; sorry stays)
1. |S'\S| <= C2 m a^-4/log m: from `anchors_fixed_law` with mu.meanCard bound; analytic constants (a^10 e^{-a/4} log-terms bounded, log m <= 10 m^{1/10}, floor m^{1/10}).
2. The Hk bound (paper section 3.4): subfamily refinement over positions with cheap_classes, dimension-drop steps, goodness of the resulting type via U_mono, then law property gives rate <= Theta; cost C6 w/a. This is the bulk (dozens of lemmas: representation labelling, V_l dimension drops, Markov on I(J), the pi_{U_J} dimension inequality).
3. Assemble: choose a0 >= max, C2; `exact` delegation into one_level.
