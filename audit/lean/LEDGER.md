# Lean ledger (development repository, now merged into lean/)

## Statement fidelity
| Tier | Files | Auditor | Verdict | Must-fix | Report |
|---|---|---|---|---|---|
| L1 | Defs.lean, Statements.lean (branch lean, 6568d98) | cold Opus | ACCEPT-WITH-CHANGES (22 equal, 1 weaker, 1 stronger) | 0 | fidelity-L1.md |
| L0b | Level/Defs.lean, Level/Statements.lean, RandomSigns.lean (branch lean-l0b) | cold Opus | ACCEPT (54 equal, 4 stronger-but-true; fields 10/10 true) | 0 | fidelity-L0b.md |
| L1b | 148321d statements: predict_of_count, count_of_predict, count_iff_predict, badSets, recovery_bernoulli_of_local, recovery_replacement_of_local | cold Opus | ACCEPT (6/6 EQUAL; predErr brute-forced at n = 2) | 0 | fidelity-L1b.md |

L1 should-fix, closed in 148321d: Bernoulli and with-replacement recovery statements added.
Cosmetics:
- closed in 148321d: count_iff_predict split into predict_of_count / count_of_predict; 𝒩 renamed S.
  Cold fidelity pass done: fidelity-L1b.md, ACCEPT. Cosmetics deferred (would touch Statements.lean mid-round):
  drop unused hinf in count_of_predict; explicit 0 < q in models 2–3; predErr docstring: 0 for b ≥ n².
- applied on lean-l0b: log-form conjunct, scope notes (modulo ldet_coord and quot_count).

## Carried to the L4 plan
- Theorem 4.1 for t′ < 1 ("densest sums") uses Lemma 2.2 at R₀ = 1, which `quot_count` does not cover
  (U₁(W_S) can be nonzero). Plan a Lemma 2.2 field at D = 1 (sublattices of ℤ^m are weakly stable), or
  another count.
- The opening-round anchor count says "by the proof of Lemma 2.10"; applying the lemma as stated with
  ε = 1/2 gives a factor 2. Constant only.
- Bridges for every field: latticefacts-map.md.

## CI runs (lean-l0b)
- 50422892151: fail (InjOn coercion);
- 50423455583: green, 17 statements, sorryAx only;
- 50425044993: green (audit cosmetics, log-form conjunct).

## Proof status (branch lean)
Validated by the coordinator: axioms read from the CI log; `git diff` of Defs/Statements/RandomSigns/Level
files shows only `sorry` bodies and imports changed; grep of proof files for sorry/admit/native_decide/
axiom/extern is empty.

| Declaration | Paper | Round | Axioms (run) |
|---|---|---|---|
| dist_ge | Lemma 5.1 | 1 | standard (50428532415) |
| recovery_of_local | Thm 1.1, model 1 | 1 | standard |
| all_targets | Prop 1.3 | 1 | standard |
| pigeonhole, pigeonhole_small_count, pigeonhole_large_count | Prop 1.4 | 1 | standard |
| recovery_bernoulli_of_local | Thm 1.1, model 2 | 2 | standard (50435354114) |
| recovery_replacement_of_local | Thm 1.1, model 3 | 2 | standard |
| completionProb_le | Cor 1.7 upper bound | 2 | standard |
| random_signs_of_local | Cor 1.7, all five conclusions | 2 | standard |
| Level.fibres | Lemma 2.5 | 2 | standard |
| Level.law_exists | Lemma 3.3 | 2 | standard |
| count_of_predict | Cor 1.6, ⇐ | 2 | sorryAx only via prediction_of_local (pinned) |

Still sorry: prediction_of_local, predict_of_count (hence count_iff_predict), local_count, Level.rank_coord_ext,
Level.entropy_experiment, Level.anchors_fixed_law, Level.one_level.

Proof routes (author APPROVED 2026-12-18):
- Lemma 5.1: Parseval + Cauchy–Schwarz via n·x = Σ a_j h_j, no projectors (round 1). Differs from the
  paper; disclose in the Lean README as "Lemma 5.1 is proved by a different elementary route".
- Lemma 3.3: same argument as the paper, which uses von Neumann's minimax theorem [vN]; Lean uses Sion's
  theorem (Mathlib `Sion.exists_isSaddlePointOn`), which contains it, via a generic finite-game lemma
  (Level/Proofs/Minimax.lean). Not a route difference. The pinned statement has no a ≥ a₀ hypothesis; for
  a < 0 it holds trivially (β < 0, point mass at ∅). Vacuous in the paper (a ≥ 3), harmless.

## CI runs (lean, prover round 2)
11 of 14 used; 2 lost to GitHub network failures (git exit 128, elan timeout); law_exists failed 4 times on
glue only (Subtype sums, instances), different error each time, so the stall rule was not hit.
Green: 50435354114 (30e8726). Report: lean/rounds/02-report.md (b46aac1, docs only).

## Round 3 (launched 2026-12-18, author authorized autonomous Lean work)
- Plan: plan-round3-prediction.md. No PFR: counting form of the entropy arguments (Gibbs via log x ≤ x−1;
  class-splitting potential Φ_j with h(p) ≥ log 2·min(p,1−p)).
- Targets: prediction_of_local (Cor 1.5, audited EQUAL), then predict_of_count (Cor 1.6 ⇒).
- Concurrent: cold fidelity check of the 148321d statements -> fidelity-L1b.md.

## Adaptive identification statements (branch lean-adaptive, d07183e)
- lean/LocalCount/Adaptive.lean: Strategy (rounds of finite queries, continuation sees only answers on Q),
  result/cost/rounds; adaptive_identification (Thm 1.9, ∃K, Δ any min-distance lower bound, rounds
  ≤ (Nat.log 2 (ℓ/Δ) + 2)²); adaptive_hadamard_of_local (Cor 1.10, conditional on LocalCountBound C).
- CI 50447382982: LocalCount.Adaptive built (sorry warnings only); run red only from the prover's in-progress
  L1/Gibbs.lean inherited from lean@d30b944. Fidelity: fidelity-adaptive.md ACCEPT (17/17, 0 must-fix);
  docstring qualifiers applied. Merge into lean after prover round 3.

## Round 3 result (validated by coordinator)
- Green CI 50449318393 (d4e20fd); report 02c75cc (docs only). 6/14 runs, none lost.
- Standard axioms only, newly: prediction_of_local (Cor 1.5), predict_of_count (Cor 1.6 ⇒), count_of_predict,
  count_iff_predict (Cor 1.6). Statements.lean diff: imports + 2 sorry bodies; Defs/Level/RandomSigns unchanged;
  grep of L1/*.lean clean.
- Route: counting form of the paper's entropy arguments (Gibbs via log x ≤ x−1; class-splitting chain with
  log 2 in place of 2 log 2 in a proof step). Disclose as "the entropy steps are formalized in counting form".
- Now sorry: local_count (Thm 1.2), Level.rank_coord_ext, anchors_fixed_law, entropy_experiment, one_level,
  Adaptive.* (statements only).
- 16 declarations use only the standard axioms.
- Merged lean-adaptive into lean (691d109).

## Round 4 result (validated)
- Green CI 50450667615 (862f80c), 1/14 runs. adaptive_hadamard_of_local proved from adaptive_identification:
  CI sorry warning only at Adaptive.lean:64 (the theorem), so sorryAx reaches the corollary only through it.
  Adaptive.lean diff: imports + corollary body only. M1 combinators (Solves, solves_done, solves_ask, mono) sorry-free.
  Route note: p = (2C+1)/log n, large case n ≥ 10000 and 2C+1 ≤ log n (constants differ from the paper's proof;
  statement unaffected).
- Coordinator split: definitions moved verbatim to Adaptive/Defs.lean (diff-checked); CI 50451300138 green.
- Round 5 launched: M2 (Lemma 7.1, finite form).

## Round 5 result (validated)
- Green CI 50452757195 (f26d278), 2/14 runs. Standard axioms only: averaging (M2a), walk_log_bound (M2c),
  walk_weight_sum_le (M2b). Pinned files unchanged; grep clean.
- Statement check by coordinator: averaging = the averaging step (P ⊆ B, |P| = ⌈q|B|⌉₊, weighted sum not
  increased); walk_weight_sum_le = Σ over walks (whole code type, roots R, monotone deadlines Fin s → Fin T,
  lengths 1..L) of |R|⁻¹2^{-T}e^{-2λ Σa} ≤ 1/2 under Σ_{y≠x} e^{-λ a(x,y)} ≤ 1/2; walk_log_bound conclusion
  is weaker by log 2 than the exact algebra (true, harmless).
- Round 6 launched: M3a (strategy correctness + rounds bound).

## Round 6 result (validated)
- Green CI 50455499744 (61a05d5), 3/14 runs. Standard axioms only: identify (general Setting), identify_concrete
  (λ-form (6), min distance ≥ Δ ≥ 1): strategy identifying every codeword, rounds ≤ (Nat.log 2 (ℓ/Δ)+2)²
  (= pinned bound), cost ≤ ℓ·(rounds bound) (crude). Pinned files unchanged; grep clean.
- Round 7 launched: M3b (potential, witness walk, cost O(λℓ)).

## Round 7 result (partial, validated)
- Prover stopped on context exhaustion (not the stall rule), 5/14 runs. Last green 50457917826 (2dbd358).
  New sorry-free files Adaptive/Potential.lean (labelled walks, wgt, w0_sum, potential_step, Core/Cov, trips),
  Size.lean (loop_exists' with trigger set, bound_W: |A'| ≤ ερ/2 from a witness walk), Extend.lean (extend by one
  phase). Pinned files unchanged; grep clean. Final cost theorem not assembled.
- Coordinator note on report item 4: no statement change needed. λ·d_min ≥ log 2 follows from (6) at the nearest
  neighbour; run the strategy with d_min ≥ Δ, and Nat.log monotonicity keeps the pinned rounds bound.
- Round 8 launched with a fresh Sonnet prover (previous lane out of context): Setting2 + transitions + cost
  induction + M4 assembly of adaptive_identification.

## Round 8 result (validated): Theorem 1.9 PROVED
- Green CI 50463893797 (21775b6), 8/14 runs (one runner disk-space kill, rerun). #print axioms:
  adaptive_identification and adaptive_hadamard_of_local → [propext, Classical.choice, Quot.sound].
  Cor 1.10 remains conditional on LocalCountBound C as a hypothesis (by statement), not via sorryAx.
- Coordinator checks: Adaptive.lean diff = one import + `exact adaptive_identification_main`; Defs, Statements,
  Adaptive/Defs, RandomSigns, Level unchanged; LocalCountAudit only gains 3 print lines; escape-hatch grep over
  Adaptive/*.lean empty. Constant K = 1188 (paper: 1250; statement is ∃ K).
- Workflow change 21775b6: "Free disk space" step (sudo rm -rf of preinstalled dotnet/android/ghc/CodeQL on the
  ephemeral runner). Reviewed: fixed literal paths, runner-only, no effect on the check steps. Accepted.
- Adaptive proof: 15 files, 3343 lines under lean/LocalCount/Adaptive/.
- Remaining sorryAx: local_count (Thm 1.2) and Level.{rank_coord_ext, anchors_fixed_law, entropy_experiment,
  one_level}. Next Lean work (L4/Level, Theorem 1.2) was the next planned step.

## 19 Dec: author adopts the relayed review's next steps
- (1) Theorem 1.9 standalone: pinned statement moved verbatim to Adaptive/Theorem.lean (imports only Adaptive.Defs
  + Final; diff-checked); lean/AdaptiveAudit.lean; lean/scripts/closure.sh; CI step "Theorem 1.9 standalone
  (always strict)": closure placeholder grep, standalone build, axiom check. Verification run 50488062141.
- (2) L3 plan: audit/lean/plan-L3.md (E0 Lemma 2.9, E0' Lemma 2.10, E1 finite entropy toolkit without PFR,
  E2–E5 Lemma 3.2, E6 Prop 3.1). Round 9 launched (fresh Sonnet prover): E0 + E0' + E1.
- (3) L4 deferred until L3 is known.
- Paper f612504: §1.3 pointer + Status sentence on the Lean proof of Theorem 1.9 and its scope.
- Correction to the coordinator's round-3 message to the author: Corollary 1.6 is NOT unconditional in Lean;
  count_iff_predict and count_of_predict assume LocalCountBound C (only predict_of_count is unconditional).
- 19 Dec: CI 50488062141 green; strict standalone step passed ("Theorem 1.9: placeholder-free closure, standard axioms only").

## Round 9 result (validated): Lemma 2.9, Lemma 2.10, entropy toolkit
- Green CI 50492213926 / 50493040662 (321125c), 6/14 runs. Standard axioms: rank_coord_ext, anchors_fixed_law
  (both modulo the LatticeFacts interface, which is a hypothesis structure), and 17 Entropy.* lemmas (gibbs,
  ent_nonneg, ent_le_log, data processing, subadditivity incl. conditional, decoding condEnt_le_of_determined,
  ent_int_array_le, log_card_l1 (constant 3e vs paper 4e), ent_subset_le, chain_rule, condEnt_bool, chain_binary,
  expect_pi_indep). Statements.lean diff: 2 imports + 2 delegations. Pinned files unchanged; grep clean; Thm 1.9
  strict step green.
- Coordinator check of definitions: FinProb = finite weights summing to 1; ent f = E[−log P(f = f ω)] (Shannon);
  condEnt = H(f,g) − H(g); gibbs and decoding statements correct (decoding assumes determinacy at every ω, incl.
  probability 0: stronger hypothesis, usable on the support).
- Unused hypotheses (prover): rank_coord_ext ignores J ⊆ K; anchors_fixed_law ignores R ≤ 2log²(3m), ε < 1. Harmless.
- Disclosure for README: Lemma 2.9 proved modulo field ldet_coord (paper's coarea step).
- Round 10 launched: E1 gaps + E2 (experiment setup).

## 19 Dec: decision-tree lane (relayed review priority 2; author forwarded)
- Branch lean-dt from 321125c (green). Pinned by coordinator:
  DecisionTree/Defs.lean (DTree, eval, depth, DT m t), DecisionTree/Theorem.lean (dt_dist, dt_count,
  dt_identification), DecisionTreeAudit.lean. Statement CI: 50495585153 (workflow_dispatch). Cold fidelity check
  running (fidelity-dt.md). Prover to follow; strict standalone CI step to be added when sorry-free; merge into lean later.
- Review's other priorities noted for after L3: Prop 5.2 (sparse range, where r1 found the repaired gap), Thm 4.1,
  deriving ldet_coord/quot_count, then L4.
- Fidelity (Opus, fidelity-dt.md): ACCEPT, 17/17 FAITHFUL or WEAKER-OK; K uniform (chosen before m, t), not
  vacuous; enumeration m ≤ 4 found no counterexample. Optional dt_identification_bigO not pinned (follows).
- DT prover launched (Sonnet, 14 dispatch runs, branch lean-dt).

## Round 10 (Sonnet): VALIDATED 19 Dec
- CI 50496958699 green at 7001a0c (report commit 877ee53: run 50498202743). 68 standard-axiom lines; sorryAx only
  in entropy_experiment, one_level, local_count. Pinned files/Adaptive/.github unchanged since 321125c; new files
  (EntropyUniform, ExperimentGreedy, Experiment, ExperimentZ) free of sorry/admit/native_decide/axiom.
- Definitions spot-checked: pj = E[1{Y_j ≠ 0}], Dset = {j : θ < p_j}, Jset = D ∪ ⋃_{h≠i} supp Y_h, Kset = D ∪ ⋃_h supp Y_h.
- Open small item: prob T (T ω) = ν(τ) for Ω0. Round 11 brief (E3 route) appended to plan-L3.md.

## Decision-tree lane: PROVED, VALIDATED 19 Dec
- CI 50500214900 green at be9c45e (lean-dt). dt_dist, dt_count, dt_identification: [propext, Classical.choice,
  Quot.sound]. Defs.lean untouched; Theorem.lean diff = 3 imports + 3 `exact ..._aux` (checked). Closure of
  LocalCount.DecisionTree.Theorem: 24 modules, no placeholder (coordinator grep). 1064 lines (Distance 443, Count 293,
  Identify 241). Routes: subcube-XOR Reed–Muller induction (no F₂ polynomials); restrictions kept on the full cube
  with 2d(F,g) = d(F₀,g₀) + d(F₁,g₁); pair count bounded by (k+1)² (coarser than paper, fits the slack).
- Coordinator added CI step "Decision trees standalone (always strict)": run 50501347133 GREEN ("Lemma 7.4 and Corollary 7.5: placeholder-free closure, standard axioms only.").
- Merge into lean deferred until round 11 ends (both touch LocalCount.lean / LocalCountAudit.lean).

## Prop 5.2 (sparse range) lane, 19 Dec
- Branch lean-sparse from lean-dt head; coordinator pinned LocalCount/Sparse/Theorem.lean (sparse_range: ∃C ∀n≥1 ∀H
  ∀d∈[n,n²], log max(1,N_H(d)) ≤ C d √δ L², δ = d/n², L = log(e/δ)), checked against paper prop:sparse by coordinator;
  statement CI 50503854235. Prover (Sonnet, 14 runs) launched; imports only Defs + L1.Distance (closure clean).
- CI usage so far: 72 runs, ≈438 runner-minutes (all December), avg ≈6 min/run.

## Round 11 (Sonnet): VALIDATED 19 Dec — E3a/E3b/messages/E3c + chain assembly, M1/M2 costs
- CI 50502931655 green at 9bfac71: 88 standard-axiom lines; sorryAx only entropy_experiment, one_level, local_count.
  Pinned/Adaptive/.github unchanged since 877ee53; new files (EntropyFibre, Pivot, Messages, MessageChain) clean.
- Coordinator spot-check: corr = y − Ŷ at pivots of U'_i, 0 elsewhere; msg6 = coset Y_i + U'_i with
  U'_i = Uf(V'_i ⊓ E_K), K global (= D ∪ ⋃ supp Y_h, recoverable as D ∪ supp Z ∪ E); msg8 = Y on D; msg4 = Y if bad.
  decode_all holds for arbitrary bad/Iof/Uf/D — expected: decoding is information-complete by design; goodness enters
  only the costs (E3d). Watch at E3d that each message's range bound is the paper's (vacuity check moves there).
- No paper-vs-Lean decoding gap found. Remaining: E3d costs M3–M8 (M3 needs pairwise independence; M7 compression),
  E4, E5, E6.
- Merged lean-dt into lean (3832ec8; audit-file conflict resolved by keeping both sides): CI 50504072092 GREEN, both strict steps pass.
- Round 12 (Sonnet) launched: E3d costs M3–M8 (M7 last), vacuity check = paper-vs-Lean cost table.

## L4 lane (author-forwarded plan, private file), 19 Dec
- Coordinator checks of the plan: ran L4-check.rb (99998 widths, 80 schedules, 768 order-4 + 257 order-8 matrices:
  all pass). Re-derived §6 split (log⁶: sparse ≤ 4S d/x; dense ≤ (54B+5) d/x; small n via 2^{n²}) and D2/D3
  (caps min(a[l],m), min(b[l],l); m ≤ 6⌊l/2⌋; log l ≥ (log n)/4; Q(n) ≤ 2d ⇒ 48B d/log n): correct.
  Deviations from paper to disclose if adopted: log⁶ split (paper log⁴), decreasing-sum recursion in §5.
- Branch l4 from green 3832ec8; prover (Sonnet, 14 runs) on A then D.
  B/C (stages, Thm 4.1) wait for L3; E integration after sparse + C.
- Drafting-agent feedback (author-forwarded): (1) CI builds only modules imported from LocalCount.lean → L4 prover told
  to import each new module in the same commit and list "Built LocalCount.L4.*" per run. (2) Shorter dyadic schedule
  (L4-row-plan §4–5, B/C) needs independent reconstruction before launching B/C → cold Opus exam launched,
  audit/l4-schedule/ (frozen main.tex, row plan, Level Defs/Statements at 3832ec8; report.md). B/C stay blocked on it + L3.
- Schedule exam (Opus, l4-schedule/report.md): INITIAL NOT-BROKEN (not fully blind: §5 derivation lines seen before
  deriving; disclosed in COVERAGE), PROOF-AUDIT VERIFIED conditional on one_level/entropy_experiment, quot_count,
  cheap_classes and the ℓ¹ count lemma. Only change vs manuscript: high-stage T = Dr³ (was Dr), opening R = 2r²; closing
  rounds become large-r high stages with no levels; final bound = Thm 4.1's. No must-fix; errata (a) first high stage
  B ≤ 2Cu, (c) m^{9/10} absorption needs large m, (d) disclose different §4 route, (e) check log_card_l1_explicit
  constant. B/C cleared to start after L3 (shorter schedule adopted, with disclosure).
- Sparse fidelity (Opus, fidelity-sparse.md): ACCEPT-WITH-CHANGES. Statement faithful (C before n,H,d; L² parse; n ≥ 1
  implicit domain; not vacuous; strong enough for Thm 1.2). Change: coordinator's module docstring wrongly says the
  proof "uses only Lemma 5.1" (paper's proof does not use it) — fix docstring after the sparse prover finishes
  (avoid mid-round conflict). Coordinator error, recorded.

## Prop 5.2 (sparse range): PROVED, VALIDATED 19 Dec
- CI 50510729101 green at b770e2d (lean-sparse); strict step "Sparse range standalone": "Proposition 5.2:
  placeholder-free closure, standard axioms only." Pinned diff vs 980e431 = 1 import + `exact Sparse.sparse_range_proof`
  (checked); closure grep clean; 1399 lines (Chernoff, Guess, Binom, Pass, Code, Arith, Main, Final). C = 1000.
  Deviations: counting Chernoff (λ = 1/(4T)) replaces Bernstein; per-Y good sample recorded in code; case 100d > n²
  trivial; key_arith constant 2. No paper gap. Docstring corrected (coordinator error). Merge into lean after round 12.

## Round 12 (Sonnet): VALIDATED 19 Dec — costs M3, M4, M5, M6, M8
- CI 50512666510 green at d3abb55: 99 standard-axiom lines; sorryAx only in the three targets; both strict steps pass.
  No pinned Level/Statements changes since 147b62b (diff = lean-dt merge only). New Cost*.lean clean.
- Paper-vs-Lean: M4 3em/w (paper 4em/w, stronger); M6 c1(w/Rq²)log(3mRq²/w) = paper at Rq = √R; M8 at Rp = R
  matches paper's (w/R²)log(3mR²/w) + d0 log(3√m); M3 s log(em/s) with E|E| ≤ Σ c²p_j² proved (expect_card_msg3_le);
  M5 as paper. Extra hypotheses: 0 < w ≤ m; ‖z‖₁ ≤ u on Zs (UNPROVED side condition, should follow from {0,±1}
  entries with support ≤ u); |I| ≤ 2βk; Good's dim bound. New lemma decode_outside_chain (paper implicit).
- Remaining L3: M7 (E4), parameter bundling (Good, Iof witness, Uf = L.U √R, D = Dset ν (e^{-a/4}/c), ρ0 = e^{-a/8}),
  the ‖z‖₁ side condition, E5, E6.
- Merged lean-sparse into lean (f380e5e, clean merge): CI 50516702397.

## L4 packages A + D (Sonnet): PROVED, VALIDATED 19 Dec
- CI 50517534478 green at 63075ea (branch l4); log shows Built LocalCount.L4.{Contracts,Fibre,Combine,Perm,Strip,
  RecArith,Rec,Dense}; combine, dense_of_rows, fibre_log, rec_bound, strip_step: standard axioms only. No pinned/
  existing-file changes since 3832ec8 (diff empty); L4 files clean (one grep hit = docstring word "axiom");
  closures of Combine and Dense placeholder-free.
- Contracts RowsBound/SparseBound/DenseBound identical to the handoff text (coordinator compared). RowsBound inherits
  u ≥ 1 from RowProblem; u = 0 handled inside strip_log. Deviations: log⁶ split via elementary (log n)⁷ ≤ n^{1/20};
  D1 sorting via Tuple.sort (no permutation charge); recursion assumes mutual agreement outside the leading square.
- Remaining L4: adapter sparse_range → SparseBound (after merging l4 into lean); B+C (rows_of_lattice; needs L3);
  E wrapper. Merge l4 into lean after round 13.
- L4 B+C launched early (Sonnet, l4): rows_of_lattice (L) (hOL : OneLevelStatement), OneLevelStatement copied verbatim from pinned one_level + adapter oneLevel_holds (non-strict) proving the copy matches. Level.Proofs.* closures verified placeholder-free. Takes B/C off the L3 critical path.

## L4+ (author-approved 19 Dec): derive the §2 interface
- Branch l4-plus from green f380e5e. Package A prover (Sonnet,
  12 runs): heights → ldet_coord, submodularity, largest minimizer, nesting, U/Phi; own strict CI step.
- Coordinator check: ldet_coord via saturated Stuhler with W = E_J and H(V+E_J) ≥ 1 is correct.
- Cold fidelity review (Opus) of the four §3 inputs vs Blackthorn's Lean (clone at 6b090d5) incl.
  joint satisfiability → fidelity-L4plus-inputs.md. C/D2 gated on CLEAR.

## Round 13 (Sonnet): VALIDATED 19 Dec — ‖z‖₁ side condition, E4, M7
- CI 50520120428 green at 05b628d: 107 standard-axiom lines; sorryAx only in the three targets; three strict steps pass.
  Pinned files unchanged since 871de0a (the .github/Sparse diff is the lean-sparse merge). ZNorm, CostM7 clean.
- l1_Zset_le discharges cost5's hZ. E4: AM-GM with free s > 0 replaces Cauchy–Schwarz; matches paper at
  log(1/ρ0) = a/8, s = √(8L/a). M7: compression via orderEmbOfFin (injective). Extra hypotheses to discharge at
  bundling: hpiv (≤ n pivots per good index; n = 2(w+d₀) from card_pivots_le + rank_coord_ext), hdel (c·p_j ≤ δρ0 off D),
  s > 0 (L = 0 case separately). Factor c in place of c−1 (harmless).
- Next (round 14): bundling + hpiv/hdel + sum of costs 1–8 into one H(Y|T) bound; E5 algebra; L = 0 case.
- L4+ fidelity (Opus, fidelity-L4plus-inputs.md): CLEAR-FOR-C-D2. All five inputs FAITHFUL in the integer-lattice
  model (exact checks ~1700 cases in Q²–Q⁴); jointly satisfiable (identity at T = 0 forces the true Gram height, so
  not vacuous); D1 constants verified (3920424 ≤ 10^7). Coordinator spot-checked dualBound (MultiscalePrefixes:568),
  LogCardBallLe (LatticePoints:303), uncrossing_log_det_rank (LargestMinimizer:291). Source-map fixes only.
- L4+ B + D1 launched on branch l4-plus-b, parallel to A.
- L4+ package A: PROVED, VALIDATED 19 Dec. CI 50521685394 green at 1979dcf (l4-plus); Built L4Plus.{Height,Minimizer};
  13 declarations standard axioms; new strict step passes (set-check also rejects sorryAx/ofReduceBool; acceptable).
  No pinned/existing file changed besides imports, audit file and the strict step. HeightData = {1 ≤ H, H(E J) = 1,
  H(V⊓W)H(V⊔W) ≤ H V·H W} with ⊔ the rational sum (= saturated join). ldet_coord type = field type with ldet := D.ld
  (checked). Eight A-owned LatticeFacts fields matched. Constant height 1 satisfies HeightData (A alone says nothing
  about the model; the model link is C/D2 + volume identities).
- L4+ B + D1: PROVED, VALIDATED 19 Dec. CI 50523352443 green at e238ca1 (l4-plus-b); Built L4Plus.{ProjOrth,ImageCard,
  DualBound}; 6 audited theorems standard axioms ("choice" = Classical.choice printed under `open Classical`).
  quot_count row: classesMod_eq_card_coproj_sub (kernel X); cheap_classes row: classesMod_orth_eq_card_proj (kernel
  orth X); dualBound copied from Blackthorn (rfl); log_dualBound_le ⇒ m0 = 3, Cnu = 10^7. Merged into l4-plus
  (bf009fa, import conflict resolved keeping both); CI 50524867847. Next: C + D2 on l4-plus.
- L4+ C (l4-plus) and D2 (l4-plus-b, from bf009fa) launched in parallel (Sonnet each, 12 runs). D2 defines its own Vol/Lower copies in DualInputs.lean (sub-namespace D2) to avoid a clash; coordinator to unify at merge.

## Round 14 (Sonnet): VALIDATED 19 Dec — Lemma 3.2 proved (not yet delegated)
- CI 50525280070 green at d7ff85d: entropy_experiment_proved = [propext, Classical.choice, Quot.sound]; 119 standard-axiom
  lines; sorryAx only via the three pinned targets; pinned files and .github unchanged since 5b91803; new files clean.
- Statement copied verbatim; `entropy_experiment_agrees : @entropy_experiment = @entropy_experiment_proved := rfl`
  compiled (definitional equality of the types). Bundle discharges hpiv (n = 2(w+⌊d₀⌋)), hdel, hperm, hI, hdim.
- Cycle: TypeDist lives in pinned Level/Statements.lean, imported by the experiment chain (also uses fibres,
  rank_coord_ext). Coordinator decision: authorize moving TypeDist verbatim to Level/TypeDist.lean, chain uses
  Proofs.*_aux, delete the rfl agreement, delegate the sorry. Round 15 (Sonnet) does this first, then E6.
- L4+ D2: PROVED, VALIDATED 19 Dec. CI 50526498794 green at 3d877c2 (l4-plus-b; 16f41c2 = report only). Built
  L4Plus.{DualInputs,CheapClasses}; lower_dual, proj_mem_dual, cheap_classes_bound, cheap_classes standard axioms
  ("choice" = Classical.choice under open Classical). Only new files + imports + audit changed. Coordinator compared
  DualInputs line by line with plan §3: Vol (empty basis allowed, ℤ-span = G ∩ X as sets, Gram det = exp 2t), Lower,
  DualVolIdentity (sign d T − d V), CatalogueEstimate (m ≥ 3, R > 1, k ≥ 1, w ≥ 0, squared norms ≤ m, witness
  X ≤ B, dim X < k, t + dim X·log R ≤ w, |P| ≤ dualBound) — all as specified and as cleared by the fidelity review.
  Deviation: lattices as Set (Vec m), not Submodule ℤ — unify with C's Vol/Lower at merge. Held on l4-plus-b
  until C returns (C's prover is pushing to l4-plus).
- L4+ C: PROVED, VALIDATED 19 Dec. CI 50527434272 green at e404b88 (5f2ed59 = report only); lower_quot, quot_count
  standard axioms; extended strict step passes. Inputs part 1 compared with plan §3: Vol (identical text to D2's),
  Lower, Q = coprojU T '' Lam V, QuotVol sign d V − d T, BallEstimate (0 < N, 1 ≤ h, 1 ≤ D, m ≤ hN, squared norms
  ≤ 4N, Lower G B (log D), rate N/D², c1 = 1 + 4(8πe+12) = Blackthorn's 1 + (8πe+12)A² at A = 2). Faithful.
- Merged D2 into l4-plus (1493964; import conflict kept both); CI 50529229803. Duplicate Vol/Lower (D2 namespace)
  and two Lam forms remain: package E to prove D2.Vol = Vol, D2.Lower = Lower (rfl) and the Lam equivalence.
- Round 15 (lean): CI 50527398874 green at 0cca747 — entropy_experiment now [propext, Classical.choice, Quot.sound];
  sorryAx only in one_level and local_count. Full validation on round-15 report.

## Inputs-instance scoping (Opus, read-only) → plan-inputs-instance.md, 19 Dec
- Blackthorn repo sorry/axiom-free (coordinator re-grep: none found); toolchain v4.36.0 / Mathlib fc4f59e vs ours
  v4.37.0-rc2 / f6cd067 (checked); our CI timeout 30 min (checked), no cache.
- Route: height laws + both volume identities directly over ℚ (needs Stuhler; Mathlib lacks Fischer/PSD det
  monotonicity); ball + catalogue via Blackthorn as a Lake dependency after moving our pin down to v4.36.0.
- Estimate (agent's inference): ~3.6k–6.6k lines, 34–61 prover rounds (central ~5k / 45). Not for this release;
  present as future work. Partial goal: the three ℚ-side inputs would reduce assumptions to the two counting
  estimates, which are direct cases of Blackthorn's proved theorems.
- Coordinator re-grep detail: sorry only in Challenge.lean / ListingChallenge.lean (challenge statements, not proofs); the two vendor hits are the English word 'admit' in docstrings. Claim stands.

## L4 B + C (Sonnet): PROVED, VALIDATED 19 Dec — Theorem 4.1 conditional on Prop 3.1
- CI 50529478387 green at 56742fe (9597677 = report only). rows_of_lattice (L) (hOL : OneLevelStatement L) :
  ∃ B, 1 ≤ B ∧ RowsBound B, and 29 other L4 lemmas: [propext, Classical.choice, Quot.sound]. Only oneLevel_holds
  (adapter, not imported by any strict closure) carries sorryAx. 10/14 runs.
- Coordinator checks: OneLevelStatement body = one_level statement verbatim (whitespace-normalized compare);
  Contracts.lean unchanged since A+D (63075ea); pinned files and .github unchanged since 3832ec8; only the
  adapter imports Level.Statements; no placeholders in L4/.
- Deviations: L explicit; C₂ → max C₂ 0; level phase H₁ ≤ 2H_{k_s} + 2X (rate O(1/r) at high stages); large-u
  level cost absorbed using u ≥ m^{9/10}; s ≤ log m levels per stage.
- Merged lean 0cca747 (green) into l4 → 565a7b1 (append conflicts kept both); CI 50531402237.
- L4+ E: PROVED, VALIDATED 19 Dec. CI 50530765192 green at 03c2837 (14beeb8 = report only). AllInputs = exactly
  {D : HeightData, quot_vol, ball, dual_vol, catalogue}; toLatticeFacts : AllInputs → LatticeFacts with standard
  axioms; D2_Lam_eq, Vol/Lower unified by rfl. No existing L4Plus/Level/pinned file changed since 1493964. Strict
  step placeholder-free. Regression tests done: U at R = 1 on E J, m = 0, quot_count with empty F and negative r;
  skipped: singleton F, coset missing 0, zero rank drop, floor transition. Satisfiability of the four inputs rests on
  the fidelity review, not on Lean. Next: merge l4-plus into l4 after the L4 wrapper; then everything into lean.

## Round 15 (Sonnet): VALIDATED 19 Dec — cycle broken, Lemma 3.2 delegated; E6 partial
- CI 50527398874 green (Task 1); 50530855445 green (E6 steps). entropy_experiment and law_exists standard axioms;
  sorryAx only in one_level, local_count. Level/Statements.lean diff = exactly the authorized edits (2 imports, TypeDist
  block removed, sorry → exact entropy_experiment_proved L); TypeDist moved verbatim (diff empty). Other pinned files
  and .github unchanged. StatementsCompat wrappers fibres_c, rank_coord_ext_c (same statements, proved by _aux).
- E6 so far: level_law_exists (law with meanCard ≤ 3e·m·e^{−a/4}), permitted_le, round_bad_empty, prob_add_not,
  anchor_mem_outLists. Remaining: |S'\S| bound, Hk(S',C') bound (§3.4, bulk), assembly + delegation. Round 16 next.

## L4 E wrapper (Sonnet): PROVED, VALIDATED 19 Dec
- CI 50533618224 green at 01e14d6 (e30befb = report only). Axioms (job log via API): local_count_of_lattice and
  sparse_bound_exists = [propext, Classical.choice, Quot.sound]; local_count_via_one_level, oneLevel_holds,
  Level.one_level, local_count carry sorryAx (expected). closure.sh LocalCount.L4.Main = 45 modules, no Statements /
  OneLevelAdapter / L4.Final. No placeholders in Main/Final.
- FINDING: pinned `local_count : ∃ C, LocalCountBound C` is unconditional (no LatticeFacts). It cannot be closed
  without an instance of the inputs. Delegation is not a one-line change. AUTHOR DECISION NEEDED: keep the
  unconditional pinned statement as an open `sorry`, or replace it by the conditional
  `local_count_of_inputs (b : AllInputs) : ∃ C, LocalCountBound C` (all sorry removed once one_level closes).
  Coordinator recommends the conditional replacement (plan §6 sketch; downstream formal results already take
  LocalCountBound as a hypothesis).

## AUTHOR DECISION 19 Dec: option 1 for Theorem 1.2
- Replace pinned unconditional local_count by the conditional local_count_of_inputs (b : AllInputs); keep the
  unconditional statement as a Prop definition (fidelity, future integration). Requirements: zero sorry, strict CI
  (ALLOW_SORRY removed), independent fidelity review of all five inputs, and the unconditional-math vs
  conditional-formal distinction explicit in paper and README.
- Done now: l4-plus merged into l4 (d0827a4, CI 50538291008); independent cold fidelity review (Opus, barred from
  the earlier review) → fidelity-final-inputs.md; paper section draft → release-drafts/formal-verification-final.tex.
- Pending: one_level (round 16) → merge l4 into lean → integration (Statements edit authorized by author).
- Independent fidelity review (Opus, cold, barred from the earlier review until its verdict): INPUTS-SOUND at
  d0827a4 → fidelity-final-inputs.md. All five FAITHFUL on the Lean text; AllInputs inhabited by the integer-lattice
  model (QuotVol at T = ⊥ forces the true height). Exact checks: 750 Stuhler pairs, 536 pairs each for both volume
  identities (dual computed independently), 400 Plücker cross-checks; zero failures. Bridges from Blackthorn's real
  lattices are hand arguments. Coordinator spot-check: all six cited Blackthorn declarations exist. Check scripts
  preserved in audit/lean/fidelity-final-scripts/. Optional: BallEstimate docstring (rank ≤ m ≤ hN); unused
  hypotheses in CatalogueEstimate only weaken it.
- AUTHOR DECISION 19 Dec: connecting to Blackthorn's Lean (an instance of AllInputs, unconditional Theorem 1.2 in Lean)
  is post-release, a v1.1. The release does not block on it. Plan: audit/lean/plan-inputs-instance.md.

## Round 16 (Sonnet): Proposition 3.1 PROVED and delegated — VALIDATED 19 Dec
- one_level_proved: statement identical to pinned one_level (whitespace-normalized, 762 chars); CI 50538586122
  green, standard axioms. Delegation 0bc4bc1: Level/Statements.lean diff = +import OneLevelProved, sorry →
  exact one_level_proved L. CI 50541184291 green: entropy_experiment, one_level standard axioms; sorryAx ONLY in
  local_count (pinned unconditional; replaced per author option 1 in the integration step).
- Round 16 report (f4d9f92): 5/14 runs; one_level_proved constants a₀ = max 3 (max a₁ (1 + log(m0+1)/10)),
  C₂ = max(C₃+1+C₆, C_A), C₆ = 34⁵(max(Cnu,0)+9); sdiff_bound constant 150·e·48¹². Formal statement slightly
  stronger than the paper's (hypothesis A j = aS j on S unused). Last build 26m50s vs 30-min timeout → told the
  integration lane to raise timeout-minutes to 60 now.

## 2026-12-20 Integration validated (lean branch)

- Run 50558774072 at 6a7c698 green: zero sorryAx in the 170-line audit; `local_count_of_inputs`
  standard axioms only; ALLOW_SORRY removed; `LocalCountStatement` is the unconditional Prop.
  Author's option-1 requirements met (zero sorry, strict CI, fidelity review INPUTS-SOUND earlier).
- CI failures 50544429418 / 50551128135 were log floods (~3M Mathlib module-system advisory lines),
  not slow builds; fixed with allowNonModules (b96371d). Coordinator had misread them as slow builds;
  author flagged the noise first. Clean full build ~14.5 min end to end (50557112133); cached ~6 min.
- Audit-check bug (wrapped #print axioms lines) fixed 6a7c698. Timeout back to the CI limit of 30
  (9b20b2e). Remaining warnings (2155: deprecations, unused tactics) deferred to v1.1; all 163
  unused-included-variable flags are type-class instances, no extra hypotheses.
