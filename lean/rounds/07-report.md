# Round 7 (M3b): partial report

Status: the witness-walk machinery of Lemma 7.2(ii) is proved and green; the final cost theorem (cost <= K0*lambda*ell) is NOT assembled. Stopped by the context budget, not by the 3-failure stall rule (CI runs used: 5 of 14; two Potential.lean errors and one Size.lean error, each fixed in one step).

## Proved (all `lean build` green, run 50457917826, no sorry)

Files: Adaptive/Potential.lean, Adaptive/Size.lean, Adaptive/Extend.lean.

- Potential.lean: labelled walks `LW`, `Uset`, weight `wgt`, `valid` (walks of length in [1,L], monotone deadlines), `w0_sum` (sum of w0 over valid <= 1/2 via `walk_weight_sum_le`), `potential_step` (one application of `averaging` with W = all valid labelled walks, giving a hitting set P of size ceil(q|B|) that keeps the potential <= 1/2), `Core`/`Cov` (witness walk with deadline-disjointness from earlier P's, and covered coordinates), `trip` (round trip p -> y -> p at deadline n-1), `connect` (step to the new pivot), `trips` (round trips over a finite set Y).
- Size.lean: `loop_exists'` (step (b) returning A', the triggering set Y, with pivot-form bounds: every y in V has |D(x,y) ∩ (Aj \ A')| <= theta, each y in Y has > theta fresh coordinates, theta|Y| <= |A'|-|A0|, |Y|+|A0| <= |A'|, A' \ A0 covered by the D(x,y), y in Y); `bound_W` (the algebra of Lemma 7.2(ii): witness walk with s >= 1, A1 ⊆ Cov, stepSum <= 2rho + 2|A1|/eps, potential sum <= 1/2, T log 2 <= lam*rho, |R| <= exp(lam*rho), q = 16 lam/eps  implies |A1| <= eps*rho/2).
- Extend.lean: `extend` (one phase of witness-walk growth: connecting step to the pivot, then round trips over Y; produces a Core walk with s <= 2|A'| + n0, stepSum <= sum_{u<n0} rho(m+u) + 2|A'|/eps, A' ⊆ Cov, ending at the pivot), plus `core_congr_Pk`, `cov_congr_Bk`.

## Not done (exact remaining work)

1. New state (namespace M3b, `Setting2 extends Setting` with fields q_lt : j<jstar -> q j = 16 lam/eps j, eps_pos, lamDelta : log 2 <= lam*Delta, Hlow : Delta*2^(H-1) <= ell): V, A, Rt, Qd, cnt, Bk, Pk, with Pk layer-jstar = Bk, invariant for each started layer j<jstar: Rt j ⊆ X, diam Rt j <= rho_j, sum_valid wgt <= 1/2, existential witness walk (Core, A(j+1) ⊆ Cov, stepSum bound, s <= 2|A(j+1)|+cnt-1 <= L = 2 ell + H) with pivot property for all y in V.
2. Transition proofs per layer step (a) via `potential_step`, (b) via `loop_exists'` + `extend` + `bound_W` (with (H-j) log 2 <= lam*rho_j from Hlow, lamDelta), (c) via `step_c`.
3. Real-valued cost budget induction (`SvR` with cost <= c) and the numeric sum (q_0 <= 512 lam; layers 1..jstar-1: q_m F_m <= 32 lam rho_{m-1}; layer jstar <= 32 lam ell; final batches; (H+1)^2 <= 16 lam ell / log 2), giving cost <= K0 lam ell, rounds <= (H+1)^2.
4. The pinned `adaptive_identification` needs the true minimum distance Delta_true >= Delta (hypothesis: attained min distance, or lamDelta field) — noted in the earlier design.

Intended final statement (not yet proved): under Setting2, `identify` strengthened so that every x in X has result x, (cost x : R) <= K0 * lam * ell, rounds <= (H+1)^2.

Remaining `sorryAx`: rank_coord_ext, anchors_fixed_law, entropy_experiment, one_level, local_count, adaptive_identification (unchanged).
