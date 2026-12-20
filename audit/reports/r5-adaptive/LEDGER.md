# r5 incremental audit: adaptive identification (ledger)

Frozen inputs: inputs.sha256 (main.tex a2f4a15d…, diff since r3 5809b088…). Auditor: cold Opus. Report: report.md.
Verdict: FIXES-NEEDED; 3 must-fix, 10 cosmetic, 58/60 checked; no mathematical error.
Math: Lemma 7.1, strategy, Lemma 7.2, proofs CONFIRMED; S1–S7 confirmed; constants recomputed; threshold n ≥ 21 tight
(0.4455 at 21, 0.5042 at 20); 436 small codes, max cost/(p_min ℓ) = 1.571; non-vacuous example exists.

Coordinator validation and fixes (applied):
- R7.3-src (must): CONFIRMED against Bshouty p. 19 (Lemma 3: OPT ≤ (ETD/log ETD)log|C| + ETD ≤ 2(ETD/log ETD)log|C|,
  base 2, credited to [158,208]) and p. 20 (Moshkov's examples: tightness). Remark 7.3 rewritten accordingly.
- R7.3-Hn (must): CONFIRMED (upper estimates, not orders). Now "for H_n they give O(n⁴/log³n), weaker than querying
  all n² entries". Earlier work sentence aligned ("when combined with the estimates of Remark 7.3").
- Status (must): CONFIRMED stale-on-acceptance. Now records the notes examination (r4), this review (r5), and that no
  second model family has examined §7.
- Cosmetics applied: "same order of entries"; "at most n²/4"; selection rule in (c); "chosen arbitrarily after the
  earlier ones"; "Of the first three rows…"; BLW density letter α and "conditions on the shape, the margins and the
  density"; "we have not tried to optimize" K.
- Declined: renaming h / d / W / ε_j (local to §7, defined there; h and d already reused elsewhere in the paper).
Unsettled (from report): novelty beyond Bshouty §2.1–2.3 (deterministic vs randomized exact learning, group testing);
strategy not simulated (proof checked by hand only).
Next gate: Codex cross-family exam of §1.3 + §7 (author runs).
