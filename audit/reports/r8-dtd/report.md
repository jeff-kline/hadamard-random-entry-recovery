# Audit r8-dtd: decision-tree application (Lemma 7.4, Corollary 7.5, comparison text)

Auditor: cold adversarial auditor (Opus 5.5, default effort). Read-only on all inputs.
Inputs: all four hashes in `inputs.sha256` match the frozen files.
Scope: `frozen/changes-since-r6.diff`. I checked the compiled `main.pdf` too: Lemma 7.4 and Corollary 7.5 are numbered as expected and there are no unresolved `??` references.

## Axis A. Mathematics

**Re-derivation before reading the proofs.** I derived each of the following before reading the paper's proofs.
- *F2 degree.* A tree of depth at most t computes the sum over its 1-leaves of the path indicators, because the paths partition the cube. Each indicator is a product of at most t literals, so the degree is at most t. A variable repeated on a path only lowers the degree, since x^2 = x and x(1+x) = 0.
- *Reed–Muller bound.* Write P = h + x_m g with deg h <= t and deg g <= t-1. Each of the four cases (g = 0; h = 0; h + g = 0; generic) gives weight >= 2^{m-t}. For t > m the bound is trivial.
- *Counting.*
  - The k = 0 case follows from the minimum distance. The bases t = 0 and m' = 0 leave only the two constants.
  - With k_b = floor(2^t mu_b) we get mu_b < (k_b+1)2^{-t}, which is the depth-(t-1) threshold. Also k_0 + k_1 <= 2^{t+1}mu < k+1.
  - Sum over k_0 + k_1 <= k of A^{k_0+k_1} equals sum over s <= k of (s+1)A^s, which is at most (k+1) sum A^s <= 2(k+1)A^k when A >= 2.
  - 1 + 2m(k+1) <= (6m)^k holds for m, k >= 1: equality analysis at k = 1 gives 1 + 4m <= 6m, and the induction step is 6m(1 + 2m(k+1)) >= 1 + 2m(k+2).
  - A_t = 6m·A_{t-1}, and the factor m (not m') is a valid overcount.
- *Corollary.* Shells start at k >= 2 because 2^{t+1}mu >= 2. Setting r = A_t e^{-p2^{m-t-1}} with r^2/(1-r) = 1/2 gives r = 1/2. That forces p = 2^{t+1-m}(t log 6m + log 4), and the sum of 2^{-k} over k >= 2 is exactly 1/2. Also p2^{m-t-1} = log(2A_t), and h = 1 + floor(log2(2^m/Delta)) <= 1 + t because Delta >= max(1, 2^{m-t}). This holds also when t >= m; in that case p > 1 anyway.

**Numerical checks.** Scratch scripts, run with Python in a virtual environment on a single core.
- *Minimum distance >= 2^{m-t}.* Holds for every (m, t) with m <= 5 and t <= 4 (t <= 2 at m = 5), including m = 4, t = 3 (|DT| = 8406, minimum distance 2 = 2^{m-t}). Equality is attained in every case with t <= m.
- *Counting bound.* Full sweep over all F for (m,t) in {(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,1),(4,2)} with k <= 4. The maximum count is 1 at k = 0 and far below A_t^k elsewhere; for example, at (4,2), k = 2 the maximum is 37 against a bound of 1152^2.
- *Condition (eq:adapt) at the paper's p.* For (m,t) = (5,1), (6,1), (7,1), (7,2), (8,2), the maximum over codewords is <= 2e-4, well below 1/2.

| ID | claim | outcome | evidence | must-fix? |
|---|---|---|---|---|
| A1 | Depth-<=t trees have F2 degree <= t (path-sum formula) | CONFIRMED | re-derived; repeated variables harmless | no |
| A2 | RM bound >= 2^{m-t}, with hint h + x_m g, deg g <= t-1 | CONFIRMED | 4-case induction works; hint omits deg h <= t and the case split, acceptable for a classical fact; enumeration agrees | no |
| A3 | mu >= 2^{-t} for distinct members | CONFIRMED | A1 + A2; enumeration (A-num) | no |
| A4 | k = 0 case: N <= 1 | CONFIRMED | two such g are at mu < 2^{-t}. For m' = 0 the proof cites "the first claim (applied with m' variables)", which is stated for m >= 1, but the m' = 0 case is trivial (mu is 0 or 1) | no (cosmetic at most) |
| A5 | Bases t = 0 or m' = 0: two constants, 2 <= A_t^k for k >= 1 | CONFIRMED | DT_t(0) = DT_0(m') = {0,1}; A_t >= 2 | no |
| A6 | Root decomposition: g fixed by i and g_b in DT_{t-1}(m'-1) | CONFIRMED | x_i queries in subtrees are eliminated on the subcube; depth stays <= t-1 | no |
| A7 | k_b = floor(2^t mu_b); threshold at depth t-1; k_0 + k_1 <= k | CONFIRMED | re-derived | no |
| A8 | Chain N <= 2 + m sum ... <= (1 + 2m(k+1))A^k <= (6mA)^k = A_t^k | CONFIRMED | every step checked, including 2 <= A^k and sum_{s<=k} A^s <= 2A^k | no |
| A9 | 1 + 2m(k+1) <= (6m)^k for m, k >= 1 | CONFIRMED | k = 1: 1 + 4m <= 6m; induction step | no |
| A10 | Induction over m' <= m with A_t fixed in m | CONFIRMED | the hypothesis is used at (t-1, m'-1) and the bound is monotone in m | no |
| A11 | Choice of p; sum = 1/2 exactly | CONFIRMED | p2^{m-t-1} = log(2A_t); sum of 2^{-k} over k >= 2 is 1/2; uses (1-p)^d <= e^{-pd} for p <= 1 | no |
| A12 | Case p > 1 and the min{2^m, ·} | GAP | When p > 1 the proof queries all 2^m points. The stated minimum then needs 2^m <= Kp2^m, that is K >= 1, which the proof does not say. It follows from Theorem 1.9 itself: the code {±1}^ℓ with p = 1 forces K >= 1. It also holds for the explicit K (1250 in the manuscript, 1188 in Lean). | cosmetic |
| A13 | h <= t+1, rounds <= (t+2)^2, including t >= m | CONFIRMED | Delta >= max(1, 2^{m-t}), so ℓ/Delta <= 2^t; querying everything takes 1 round | no |
| A14 | Hypotheses of Theorem 1.9 as stated: binary code with \|X\| >= 2, 0 < p <= 1, codewords in {±1}^ℓ | CONFIRMED | constants give \|X\| >= 2. The 0/1-to-±1 identification is implicit ("a code word of length 2^m"); Hamming distance is unchanged | no |
| A15 | "In particular O(t2^t log m) for m >= 2" | CONFIRMED | t log 6m + log 4 <= C t log m for m >= 2, t >= 1 | no |
| A16 | Symbol reuse inside the new subsection: h (polynomial in the RM hint vs. h of Theorem 1.9 used in the corollary proof), A_t (vs. the sets A_j in the proof of Theorem 1.9), g (an assignment in Remark 7.3) | IMPRECISE | the clash does not change any argument; renaming the RM-hint polynomials (say u + x_m v) would remove the h collision | cosmetic |

## Axis B. Comparison and citations

Sources:
- Bshouty survey (frozen PDF), pp. 39–40 and printed p. 59.
- arXiv:1901.07750, abstract page plus text of the v1 PDF fetched from arXiv. I read the statements only: §1.3 Theorem 1 and its footnote, Table 1, §1.4, and Corollary 10.

| ID | claim | outcome | evidence | must-fix? |
|---|---|---|---|---|
| B1 | Bshouty Theorem 8: Ω(2^t log m) <= OPT_AD <= OPT_NAD <= O(t2^{2t} log m) | CONFIRMED | survey PDF p. 40: "Ω(2^d log n) ≤ OPT_AD(C) ≤ OPT_NAD(C) ≤ O(d2^{2d} log n)" for DT_d; the substitution d → t, n → m is correct | no |
| B2 | Open Problem 6.1: close the gap | CONFIRMED (label imprecise) | printed p. 59, §9 "Problems and Open Problems", Section 6 item 6.1 repeats Theorem 8 and says "Close the gap between the lower and upper bound." The survey numbers it as item 6.1 of a list headed "Problems and Open Problems", not as "Open Problem 6.1"; the label is a fair paraphrase | cosmetic |
| B3 | §7: "reduces the gap for adaptive strategies to a factor O(t)" | CONFIRMED | O(t2^t log m)/Ω(2^t log m) = O(t), inheriting Bshouty's lower bound for adaptive strategies; the qualifier "for adaptive strategies" is present | no |
| B4 | Intro §1.3: Bshouty's bound "is thereby reduced by a factor 2^t, leaving a gap of O(t)" | OVERCLAIM | The factor 2^t is exact, but only for OPT_AD. Theorem 8's upper bound and Problem 6.1 both concern OPT_AD and OPT_NAD, and Corollary 7.5 leaves the nonadaptive gap at O(t2^t). The intro, unlike §7, omits "for adaptive strategies". Fix: "... is thereby reduced, for adaptive strategies, by a factor 2^t ...". | must-fix |
| B5 | BHZ deterministic poly-time bound 2^{5.83t} + 2^{2t+o(t)} log m | CONFIRMED | arXiv abstract: "a deterministic polynomial time algorithm that asks 2^{5.83d}+2^{2d+o(d)}log n queries"; Table 1 agrees | no |
| B6 | BHZ randomized bound Õ(2^{2t}) + 2^t log m (also Õ(4^t) in Earlier work) | CONFIRMED | abstract and §1.4. BHZ's footnote: "Õ(T) is O(poly(d)·T)". Corollary 10 is explicit: O(d^5 2^{2d} + 2^d log n), Monte Carlo, 2 rounds | no |
| B7 | "The randomized bound is smaller than ours when log m is large compared with 2^t, and larger when log m is small compared with 2^t/t" | WRONG (first half, as literally stated) | Here Õ hides poly(t): BHZ Cor. 10 gives O(t^5 4^t + 2^t log m), while ours is Θ(t2^t log m). The randomized bound is smaller only when log m ≫ t^4 2^t. In the window 2^t ≪ log m ≪ t^4 2^t it is larger; for example, log m = t2^t gives t^5 4^t vs t^2 4^t. The second half is true but weaker than the precise threshold t^4 2^t. Fix: "smaller than ours when log m is large compared with t^4 2^t, and larger when it is small compared with t^4 2^t (the randomized bound is O(t^5 4^t + 2^t log m) [BHZ, Corollary 10])", or say "compared with 2^t times a polynomial in t". | must-fix |
| B8 | Abstract: "improving the previous deterministic bound O(t4^t log m)" | CONFIRMED, wording IMPRECISE | Previous deterministic bounds: Bshouty's information-theoretic t4^t log m and BHZ's poly-time 2^{5.83t} + 2^{2t+o(t)} log m. The two are formally incomparable because the sign and size of o(t) are unspecified. t2^t log m beats both for large t, since 2^{2t+o(t)} ≥ 2^{1.5t} ≫ t2^t eventually. So "improving" is true, and comparing a running-time-free bound with Bshouty's running-time-free OPT bound is like with like. Two refinements: "the previous deterministic bound" (singular) would be more exact as "the best previous bound on deterministic query complexity", and the abstract does not say that running time is ignored, while §7 does. | cosmetic |
| B9 | Earlier work: deterministic bounds O(t4^t log m) [Bs Thm 8] and poly-time 2^{5.83t} + ... [BHZ]; randomized Õ(4^t) + 2^t log m [BHZ] | CONFIRMED | as B1, B5, B6. The survey's Theorem 11 (2^{13d+o(d)} log n) and Kushilevitz–Mansour (2^{18d+o(d)} log n per BHZ) are dominated, so omitting them is fine | no |
| B10 | Bibitem BHZ (authors, title, 2019, arXiv:1901.07750) | CONFIRMED | matches the arXiv page (v1, 23 Jan 2019, the only version) | no |
| B11 | Notation: 4^t (abstract, Earlier work) vs 2^{2t} (intro, §7) for the same quantities | IMPRECISE | consistent in value; mixed notation | cosmetic |

## Axis C. Consistency and scope

| ID | claim | outcome | evidence | must-fix? |
|---|---|---|---|---|
| C1 | New §1.3 paragraph matches Corollary 7.5 | CONFIRMED except B4 | O(t2^t log m), deterministic adaptive membership queries | no (B4 counted separately) |
| C2 | Abstract "such queries" = deterministic adaptive; matches Cor. 7.5 | CONFIRMED | the antecedent is "O(pℓ) deterministic adaptive queries" | no |
| C3 | Abstract and intro state O(t2^t log m) without m >= 2 (and t >= 1) | IMPRECISE | at m = 1 the expression is 0 but at least one query is needed; Cor. 7.5 correctly says "for m >= 2" | cosmetic |
| C4 | Status sentence on the decision-tree addition | CONFIRMED / UNVERIFIABLE | Its description of the review matches what this audit independently found: the counting lemma reconstructs, and small cases enumerate cleanly. I cannot verify the literature-search claim beyond BHZ (Jan 2019), whose Table 1 lists no deterministic bound of order t2^t log m. The sentence reports a search and does not claim novelty outright, so it is acceptable. Status also correctly does not claim that Cor. 7.5 is formalized. | no |
| C5 | Notation clash: t, m in §3 and §7 vs. depth/variables | IMPRECISE | t is a round/time index in the proof of Theorem 1.9 and is used in §3; m appears in §3 (rows) and in Notation ([m]). The run-in subsection redefines t, m locally without saying so; no argument is affected. A16 covers h, A_t, g. | cosmetic |
| C6 | \label{sec:dt} placed after the run-in \sub (no counter stepped) | IMPRECISE | the label would resolve to Remark 7.3's number; it is currently unreferenced, so nothing renders wrong | cosmetic |
| C7 | Contradictions elsewhere (Organization, Earlier work "no earlier bound of order pℓ", Remark 7.3, Corollary 1.10 text) | CONFIRMED | no contradiction found; Organization updated; §7 running-time caveat matches Theorem 1.9's | no |

## Coverage

- Every item in the brief is covered.
  - Axis A: all items, re-derived before reading the proofs, plus enumeration.
  - Axis B: Bshouty Theorem 8 and Problem 6.1 against the frozen PDF; the d → t, n → m substitution; the exactness of the O(t) gap; BHZ bounds against the arXiv abstract and the v1 PDF text (Theorem 1 footnote, Table 1, Corollary 10); the comparison sentence; abstract fairness.
  - Axis C: all items.
- Not covered: whether post-2019 literature contains a deterministic bound of order t2^t log m. That was outside my allowed sources.

Must-fix items:
1. **B4.** Add "for adaptive strategies" in the intro sentence about Bshouty's bound.
2. **B7.** Correct the randomized-versus-ours threshold. Õ hides poly(t), and the explicit BHZ bound is O(t^5 4^t + 2^t log m).

Cosmetic items: A12, A16, B2, B8, B11, C3, C5, C6.

```
VERDICT: FIXES-NEEDED
MUST-FIX: 2   COSMETIC: 8   CHECKED: 34/34
```
