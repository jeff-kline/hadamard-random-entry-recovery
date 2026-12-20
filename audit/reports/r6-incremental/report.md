# R6 incremental audit: changes since r5

Scope: `frozen/changes-since-r5.diff`. All four input hashes were checked against `inputs.sha256` and match. The frozen `main.pdf` (20 pp.) contains the changed text: the abstract, the delta_n >= 1 sentence, the ETD >= 2 parenthetical, log(2+pl) and K = 1188 all appear in the `pdftotext` output.
Lean evidence: the files under `lean/` in this repository (branch `lean`, at the cited commit), and the axiom lines of CI run 50488062141. That run is on branch `lean`, commit 764d2fb ("Theorem 1.9 as a standalone, placeholder-free target"), and succeeded. The local checkout is at 9532ac2 plus one uncommitted line in `LocalCount.lean`. Against 764d2fb it changes only `Level/Proofs/{Anchors,Rank}.lean` and `Level/Statements.lean`, so the CI output applies to every statement cited below.
Status: COMPLETE. All four axes are checked.

## Axis A: abstract vs body

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| A1 | "For each fixed Hadamard matrix ... uniformly random set of O(N) entries determines it ... probability tending to one" | CONFIRMED | Thm 1.1 (first model): with q = C'/log n, i.e. ceil(C'N) cells, failure <= n^2 e^{-C'n/(2 log n)} -> 0. The bound is uniform over fixed H. | no |
| A2 | "matches the scale of Blackthorn's upper bound exp(O(N))" | CONFIRMED | Intro, Bl Thm 3.1; Thm 1.2 at d = n^2. | no |
| A3 | Pigeonhole: positive fraction of every large order from o(N) random entries would improve the bound | CONFIRMED | Prop 1.4(i): fixed p > 0, b_n = o(N_n), all large n with H_n nonempty, cells independent of X, so log|H_n| = o(N_n). "Positive fraction" = success probability >= p for uniform X. | no |
| A4 | "At every order admitting a Hadamard matrix", fixed set > n^2/4, "yet O(N) adaptive queries identify every one of them with certainty" | IMPRECISE | Prop 1.3 and Cor 1.10 are stated for n >= 2. The quantifier "every order admitting" includes n = 1, where N = n^2/log n is undefined (log 1 = 0). The fixed-set half is still true at n = 1 (H_1 = {(1),(-1)}, so one cell > 1/4 is needed), but no numbered result covers it. For n >= 2, Cor 1.10 covers every order, small n included: K' absorbs n <= max{20, e^{C+1}} by querying all entries, and |H_n| >= 2. Fix: "At every order n >= 2 admitting ...". | cosmetic |
| A5 | General adaptive sentence vs Thm 1.9 | CONFIRMED | (2) is sum_{y != x} (1-p)^{d(x,y)} <= 1/2, which is exactly the expected number of y != x that agree with x on a p-sample (the text under Thm 1.9 says so). "Competing codewords" is read as codewords other than x consistent with the observations. O(pl) = Kpl with absolute K. p > 0 is automatic: at p = 0 the sum is |X| - 1 >= 1. "Deterministic adaptive" matches. The abstract omits the (h+1)^2 rounds bound, which is fine. | no |
| A6 | Local counting sentence: n >= 2, ball of radius d, n <= d <= n^2, about a sign matrix, exp(O(d/log n)) | CONFIRMED | Thm 1.2: the same quantifiers and range, any sign matrix as center, log max(1, N_H(d)) <= C d/log n. | no |
| A7 | "The recovery results follow from a local counting theorem" | CONFIRMED | Thm 1.1 (proof in Sec 7) and Cor 1.10 (proof via Thm 1.2 + Thm 1.9). | no |
| A8 | "proof combines ... determinant-potential method with an entropy argument for sums of sparse integer vectors" | CONFIRMED | Sec 1.4 and Lemma 3.x (descriptive). | no |
| A9 | Final equivalence "along any infinite set of orders at which Hadamard matrices exist ... exactly when observing o(N) ... permits prediction ... vanishing error" | IMPRECISE | Matches Cor 1.6: infinite N with H_n nonempty; log|H_n| = o(N_n) iff there exist b_n = o(N_n) with e_{b_n}(n) -> 0; e_b is the optimal error at a uniform unrevealed cell. The reading must be existential: some o(N) budget works. A universal reading ("any o(N) budget") is false: b_n = 0 gives e_0 = 1/2, because negating H_n preserves it. "Observing o(N) entries permits" allows the false reading. The abstract does not say that (=>) is unconditional and (<=) uses Thm 1.2, which is acceptable for an abstract. Optional fix: "observing some o(N) number of ...". | cosmetic |

No OVERCLAIM found in the abstract. The removed sentence about optimality "at orders with at least exp(cN)" and the removed sentence on Blackthorn's question are not replaced by stronger claims.

## Axis B: mathematics of the corrections (re-derived before reading the new text)

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| B1 | Cor 1.7: the delta_n >= 1 case is trivial; otherwise the chain is valid | CONFIRMED | The old last step `(1-d)|H|2^-m >= (1-d)p_n` multiplies `|H|2^-m >= p_n` by 1-d, which is valid only for d <= 1. For d >= 1 the claimed lower bound 1-d is <= 0, so it is trivial. The conditional is well defined: H_n is nonempty, so p_n >= 2^-m > 0. The two-sided bound on p_n holds for every d, because E|G_M| >= (1-d)|H_n| does not need d < 1. The log form needs d <= 1/2: log2(1/(1-x)) is convex, and its chord through (0,0) and (1/2,1) gives <= 2x. | no |
| B2 | (7) from (6) via a pair at distance Delta | CONFIRMED | |X| >= 2 by the definition of a binary code, so the finite minimum Delta is attained by some x != y. That term of (6) gives e^{-lambda Delta} <= 1/2. The old wording ("a nearest neighbour of any codeword") gave only lambda d_x >= log 2 with d_x >= Delta, which does not imply (7). | no |
| B3 | Rem 7.3: when ETD >= 2, ETD <= 8pl and Lemma 3 give O((pl)^2/log(2+pl)) | CONFIRMED | f(x) = x/log2 x has f' proportional to ln x - 1. It decreases on [2,e] and increases on [e,inf), with f(2) = 2, f(e) = e ln 2 ~ 1.88, f(4) = 2. So for 2 <= ETD <= 8pl (which forces 8pl >= 2), f(ETD) <= sup_{[2,8pl]} f = max(2, f(8pl)). The non-monotonicity on [2,e] is absorbed by the max(2, .) and does not break the claim. With log2|X| <= 2pl/ln 2, the Lemma 3 expression is <= max(2, 8pl/log2(8pl)) * 2pl/ln 2 + 8pl. Because pl >= 1/4 here and x/log(2+x) is increasing and positive on [1/4,inf), each term is O((pl)^2/log(2+pl)). The O(n^4/log^3 n) figure for H_n is consistent: pl ~ (C+1)n^2/log n, and ETD >= 2 because |H_n| >= 3. | no |
| B4 | Prop 3.1 grammar: C'_i = anchor equations for S' AND cheap with mu-probability >= 1-eps | CONFIRMED | Sec 3.4 uses both conditions. Membership of a_i: "true row satisfies the anchor equations, and ... cheap with probability at least 1-eps". Differences lie in W: "both satisfy the anchor equations of S'". Choice of J: "expected fraction of members not cheap is at most eps", the per-member cheapness bound. The new grammar matches this use. The old one could be misread as quantifying cheapness over the anchors j. | no |
| B5 | Earlier work: "the general bound ... gives O((pl)^2/log(2+pl)) queries under the hypothesis of Thm 1.9" | IMPRECISE | Rem 7.3 now restricts this to ETD >= 2, but the Earlier-work sentence does not carry the restriction. When ETD = 1 the Lemma 3 expression is undefined. (Checked by hand: ETD = 1 iff |X| = 2. For |X| >= 3 the coordinatewise majority g agrees with >= 2 codewords at every coordinate. When |X| = 2, one query suffices, so the claimed order still holds.) The suggested correction asked to handle ETD = 1 separately. The new text restricts to ETD >= 2 instead and never says what happens at ETD = 1. Fix: append "(one query suffices when ETD = 1, that is, |X| = 2)" in Rem 7.3, or add "when ETD >= 2" in Earlier work. | cosmetic |

## Axis C: Lean claims in the paper

Paper claims checked: Sec 1.3 ("complete formal proof in Lean, described at the end of the paper") and the Status paragraph.

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| C1 | Thm 1.9 is fully formalized, with a faithful statement | CONFIRMED | `Adaptive/Theorem.lean` `adaptive_identification`. It quantifies over all Fintype index types with card = l, X : Finset (iota -> Bool) with 2 <= |X|, 0 < p <= 1, and (2) written with `hammingDist`. The conclusion has one `S : Strategy iota` for all x in X, with `S.result x = x`, cost <= K p l and rounds <= (Nat.log 2 (l/Delta) + 2)^2. Since Delta <= l, Nat.log 2 (floor(l/Delta)) = floor(log2(l/Delta)), so this is (h+1)^2. `Strategy` (`Adaptive/Defs.lean`) is an inductive tree `done x \| ask Q (next : (Q -> Bool) -> Strategy)`: each round is a set chosen from earlier answers. Cost counts queries along the path. So this is a genuine deterministic adaptive strategy, and K is absolute (exists K, forall ...). | no |
| C2 | "uses only Lean's standard axioms, and depends on no unproved statement" | CONFIRMED | CI 50488062141: `'LocalCount.Adaptive.adaptive_identification' depends on axioms: [propext, Classical.choice, Quot.sound]`, in both the standalone and full reports. The CI step "Theorem 1.9: placeholder-free closure, standard axioms only." passed. It greps the import closure (`scripts/closure.sh LocalCount.Adaptive.Theorem`) for sorry/admit/native_decide/axiom whether or not ALLOW_SORRY is present. | no |
| C3 | "Delta allowed to be any positive lower bound for the least distance" | IMPRECISE | Lean has `Delta : Nat`, `1 <= Delta`, and Delta <= every pairwise distance. Literally, that is "any positive integer lower bound". The two are equivalent in strength. Distances are integers, so a real lower bound Delta_r >= 1 gives ceil(Delta_r) <= d_min. A real Delta_r in (0,1) can be replaced by 1. h is nonincreasing in Delta, so the Lean bound implies the real-Delta version. Fix (optional): "any positive integer lower bound". | cosmetic |
| C4 | K = 1188 | CONFIRMED | `Adaptive/Final.lean:103` `refine ⟨1188, ?_⟩` in `adaptive_identification_main`, which `adaptive_identification` returns via `exact`. The p > 1/2 branch queries everything (cost l <= 1188 p l). | no |
| C5 | "Lean 4 with Mathlib" | CONFIRMED | `lean-toolchain` v4.37.0-rc2; `lakefile.toml` requires mathlib4. | no |
| C6 | Prop 1.3 formalized in full | CONFIRMED | `all_targets`: n >= 2, H_n nonempty, 4|M| <= n^2, so there are distinct Y, Y' in H_n agreeing on M. The "Hence ... fixed or random" clause is immediate. Axioms are standard (CI). | no |
| C7 | Prop 1.4 "formalized in full" | OVERCLAIM | The main inequality (`pigeonhole`, times \|F\|; `MaskLaw` has nonneg, sum_one and support <= b) is formalized, and so are (i) (`pigeonhole_small_count`) and the inequality of (ii) (`pigeonhole_large_count`, per order). All have standard axioms. But Prop 1.4(ii) ends with "On N, Theorem 1.1 is optimal up to the value of the constant". Its proof uses Theorem 1.1 ("Theorem 1.1 succeeds with probability tending to one ..."), which is formalized only conditionally on Thm 1.2 and has no unconditional Lean counterpart. So "in full" is not literally true of the proposition as stated. Fix: either move that sentence out of the proposition into the text after it, or write "Proposition 1.3 and Proposition 1.4, apart from the final sentence of (ii), which uses Theorem 1.1, are also formalized". | must-fix |
| C8 | Thm 1.2 not formalized | CONFIRMED | `Statements.lean:146` `local_count : exists C, LocalCountBound C := by sorry`; CI shows `sorryAx` for it. `LocalCountBound` takes d : Nat. That is implied by the paper's statement (N_H(d) = N_H(floor d)), so the hypothesis is no stronger than Thm 1.2. | no |
| C9 | Thm 1.1, all three sampling models, takes Thm 1.2 as a hypothesis | CONFIRMED | `recovery_of_local` (ceil(qn^2)-subsets, as a count <= bound * binomial), `recovery_bernoulli_of_local` (sum q^\|M\|(1-q)^{n^2-\|M\|} over bad sets) and `recovery_replacement_of_local` (draw sequences Fin s -> Cell n, observed set = image, count <= bound * (n^2)^s). All assume `LocalCountBound C` with q >= 2C/log n (C' = 2C, as in the proof) and q <= 1. Axioms are standard. | no |
| C10 | Cor 1.5 conditional | CONFIRMED | `prediction_of_local`: the same inequality. `predErr` with `errMass` uses min(#true, #false)/class size, i.e. the optimal predictor averaged over unrevealed cells. | no |
| C11 | Cor 1.6 conditional | CONFIRMED | `count_iff_predict` assumes `LocalCountBound C`. Lean proves (=>) unconditionally (`predict_of_count`, standard axioms). The paper's grouping understates this but is accurate for the iff. | no |
| C12 | Cor 1.7 conditional | CONFIRMED | `random_signs_of_local`. Lean states the joint form (1-delta) p_n <= P(exactly one), which is equivalent to the conditional claim because p_n > 0, and true for every delta. That matches the coordinator's note that Lean already handled the delta_n >= 1 case. The last bound is stated as p_n <= exp(C n^2/log n - s log 2); the paper's exp(-(2 log 2 - 1) C N_n) follows in one line from s >= 2CN_n. | no |
| C13 | Cor 1.10 conditional | CONFIRMED | `Adaptive.lean` `adaptive_hadamard_of_local` (hC): there is K' such that for all n >= 2 with H_n nonempty there is one strategy with result = H, cost <= K' n^2/log n and rounds <= K' log^2 n. Axioms are standard. | no |
| C14 | Sec 1.3: "complete formal proof in Lean, described at the end of the paper" | CONFIRMED | The pointer resolves to the Status section, which describes the proof. Content is as in C1–C4. | no |
| C15 | A reader can check the Lean claims | GAP | Neither Sec 1.3 nor Status gives a repository, branch or commit for the formalization. A reader of the PDF cannot check C1–C13. Suggest citing the branch and the commit (CI-verified at 764d2fb) or a tagged release. | cosmetic |

## Axis D: citation of Bshouty, arXiv:1706.03935v1

Location: Lemma 3 is on PDF page 19 (printed p. 19). Its proof and Moshkov's examples are on PDF p. 20 (printed p. 20). The paper cites p. 20 only for the examples, which is correct. The brief said Lemma 3 is on p. 20, but it is on p. 19. The paper gives no page for Lemma 3, so this is not a paper defect.

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| D1 | "credited there to Hegedűs and Moshkov" | CONFIRMED | "Lemma 3. [158,208]". [158] = T. Hegedüs, Generalized teaching dimensions ..., COLT 1995; [208] = M. Y. Moshkov, On conditional tests, 1983. Note: Bshouty's prose says "In [158,208], Moshkov proves the following bounds". The credit rests on the citation pair. | no |
| D2 | Form of the bound: (ETD/log2 ETD) log2\|X\| + ETD | CONFIRMED | (4): OPT_AD(C) <= (ETD(C)/log ETD(C)) log\|C\| + ETD(C). Bshouty p. 19: "Throughout the paper, we write log x for log2 x." Lemma 3 also has a second form (2 ETD/log ETD) log\|C\| and a lower bound, neither of which the paper uses. | no |
| D3 | "Moshkov's examples [Bs, p. 20] show that it cannot be improved for general classes" | IMPRECISE | p. 20: "for any two integers t and l, an example of a class C_{t,l} where OPT_AD = Omega(ETD/log ETD * log\|C\|). So the upper bound in the above lemma is the best possible." That is optimality up to a constant factor, not exact unimprovability. Fix: "cannot be improved by more than a constant factor". This text predates the diff but sits in the changed sentence. | cosmetic |
| D4 | Parenthetical "(an expression that requires ETD >= 2)" | IMPRECISE | The mathematics is correct: log2 1 = 0. Bshouty's Lemma 3 says "Let C be any class of Boolean functions" and has no such condition, so the parenthetical is the author's gloss. It sits inside the clause "the bound in [Bs, Lemma 3] ... states that ... (an expression that requires ETD >= 2)", so a reader can take it as part of what Lemma 3 states. Fix: move it into its own sentence, e.g. "The expression is defined only when ETD >= 2." | cosmetic |
| D5 | Page reference p. 20 for the examples | CONFIRMED | PDF p. 20 carries the printed page number 20 and contains the C_{t,l} examples. | no |

## Coverage

Checkable claims: 34 (A: 9, B: 5, C: 15, D: 5). Checked: 34/34.
Not reached or out of scope:
- I did not rebuild the Lean project locally. The axiom and closure claims rest on the CI log of run 50488062141 and on reading the statements, not on a local `lake build`.
- I did not check whether the Lean proof terms follow the paper's proofs. Only the statements and the axioms were compared.
- Text outside the diff was read only where needed to judge it, e.g. the proof of Cor 1.10 for small n, Sec 3.4 and the proof of Prop 1.4.

## Findings summary

- Must-fix (1): C7. "Propositions 1.3 and 1.4 are also formalized in full" overclaims. The last sentence of Prop 1.4(ii) invokes Theorem 1.1, which Lean has only conditionally on Theorem 1.2.
- Cosmetic (7):
  - A4: n = 1 falls under "every order admitting".
  - A9: "observing o(N)" should read as existential.
  - B5: Earlier work lacks the ETD >= 2 qualification, and ETD = 1 is not addressed.
  - C3: in Lean, Delta is a positive integer.
  - C15: no repository or commit pointer for the formalization.
  - D3: "cannot be improved" should say up to a constant factor.
  - D4: placement of the ETD >= 2 parenthetical.

```
VERDICT: FIXES-NEEDED
MUST-FIX: 1   COSMETIC: 7   CHECKED: 34/34
```
