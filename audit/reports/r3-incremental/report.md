# R3 incremental audit: Corollary 1.7, the r2 corrections, the gap half-sentence

## Integrity and method

`shasum -a 256` on frozen/ matched inputs.sha256 for all four files (cor17-and-gap.diff 4c3f154e…, main.pdf e3e4a1a5…, main.tex 91c53807…, r2-corrections.diff ee2a9994…). The PDF (pdftotext) contains the new text and numbering, so it was compiled from the frozen tex.

Order of work: I derived Corollary 1.7 from Theorems 1.1 and 1.2 before reading its proof. Then I checked each r2 hunk against the lemma or theorem it describes. Only after that did I read the cross-family exam. The Blackthorn checks used the frozen txt: the Lean paragraph at lines 2048–2059, §6 at lines 2020–2047, and the introduction at lines 60–72.

Numerical check: I brute-forced orders 2 and 4 (8 and 768 Hadamard matrices; minimum distances 2 and 4, as Lemma 5.1 predicts). The script is not part of the published audit record.

My own derivation of Corollary 1.7 (before reading the proof): fix M. Then P(exists | M) = |P_M| 2^{-m}, and |G_M| ≤ |P_M| ≤ |H_n|. Theorem 1.1, in the uniform-set model, gives E|G_M| ≥ (1−δ_n)|H_n|. The number of patterns with exactly one completion equals |G_M|. These four facts give every claim of the corollary. This matches the proof as written.

## Findings table

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| C17-a | p_n ≤ \|H_n\|2^{-m} | CONFIRMED | Given M, the signs are uniform on 2^m patterns. Existence of a completion means the pattern lies in P_M, and \|P_M\| ≤ \|H_n\|. Exact at n=4, m=13..16 (equality). | no |
| C17-b | (1−δ_n)\|H_n\|2^{-m} ≤ p_n | CONFIRMED | \|P_M\| ≥ \|G_M\|. Theorem 1.1's failure event for a fixed H is exactly H ∉ G_M, in the uniform model with ⌈qn²⌉ cells, so E\|G_M\| ≥ (1−δ_n)\|H_n\|. At n=2 and n=4 the inequality holds for every m with δ replaced by the true worst-case failure probability (e.g. n=4, m=10: p=0.5897 ≥ 0.4361; m=12: 0.1848 ≥ 0.1821). | no |
| C17-c | identity P(exists)=E\|P_M\|/2^m; E U_M = E\|G_M\| | CONFIRMED | Exact enumeration over all M at n=2,4. Monte Carlo with fresh (M, signs) agrees: n=4, m=8: 0.9513±0.0011 vs exact 0.9507; m=10: 0.5897±0.0025 vs 0.5897; m=12: 0.1860±0.0020 vs 0.1848. U_M = \|G_M\| holds exactly, since patterns with exactly one completion biject with G_M. | no |
| C17-d | P(exactly one \| exists) ≥ 1−δ_n | CONFIRMED | E U_M 2^{-m} ≥ (1−δ_n)\|H_n\|2^{-m} ≥ (1−δ_n)p_n. Also p_n>0 because H_n ≠ ∅. Holds numerically with the true δ at every m for n=2,4. | no |
| C17-e | log form, 0 ≤ θ_n ≤ 2δ_n if δ_n ≤ 1/2 | CONFIRMED | θ_n = log₂(\|H_n\|2^{-m}/p_n) ∈ [0, log₂(1/(1−δ_n))]. f(x)=−log₂(1−x) is convex with f(0)=0 and f(1/2)=1, so it lies below the chord 2x on [0,1/2]. | no |
| C17-f | Thm 1.2 at d=n² gives log\|H_n\| ≤ CN_n | CONFIRMED | Any two n×n sign matrices differ in at most n² entries, so N_H(n²)=\|H_n\| for every centre. d=n² is in the range [n,n²] for n ≥ 2. | no |
| C17-g | the proof of Thm 1.1 uses C'=2C | CONFIRMED | Section 6: "With C from Theorem 1.2 and C'=2C"; the step e^{Cd/log n−qd} ≤ e^{−qd/2} needs exactly q ≥ 2C/log n. | no |
| C17-h | p_n ≤ exp(−(2log2−1)CN_n) | CONFIRMED | p_n ≤ exp(CN_n − m log2) with m ≥ qn² ≥ 2CN_n. The exponent is C(1−2log2)N_n, and 2log2−1 ≈ 0.386 > 0. | no |
| C17-i | domain: n ≥ 2, H_n ≠ ∅, δ_n ≥ 1, m=n², empty q-range | CONFIRMED | When δ_n ≥ 1 the lower bounds are vacuous but true. At q=1, M is the whole grid and every claim is exact (p_n=\|H_n\|2^{-n²}). If C' > log n the q-interval is empty and the corollary is vacuous. None of these cases breaks the statement. | no |
| C17-j | small cases n=2,4 | CONFIRMED (vacuous) | The theorem's δ_n = n²e^{−qn/2} exceeds 1 for every m at n=2 (≥1.47) and n=4 (≥2.17), so the corollary's bounds are trivially true there. Exhaustive data force C ≥ log768·log4/16 ≈ 0.575, so C' ≥ 1.15 and the q-interval is empty at n=2. The underlying inequalities hold with the true δ (C17-b, C17-d). | no |
| C17-k | lead-in: "The pigeonhole bound is also sharp at the scale of Theorem 1.1" | WRONG | The bound shown sharp is p_n ≤ \|H_n\|2^{-m}, i.e. \|P_M\| ≤ \|H_n\|: each matrix realizes one pattern. That is not the pigeonhole bound of Proposition 1.4, nor the introduction's \|H\| ≤ 2^b/p. At b=m those bounds exceed the truth by the factor 2^m/\|H_n\| ≈ 1/p_n ≥ e^{(2log2−1)CN_n}: Prop 1.4 with B=1 gives P(determined) ≤ 2^m/\|H_n\| > 1, which is vacuous. So Corollary 1.7 measures exactly how far the pigeonhole bound is from sharp at this scale. Example: n=4, m=13 gives P(determined)=1 but a Prop 1.4 bound of 2^13/768 ≈ 10.7. Suggested fix: "The trivial bound p_n ≤ \|H_n\|2^{-m}, which holds because each Hadamard matrix realizes one sign pattern, is sharp at the scale of Theorem 1.1." Optionally add that Prop 1.4 at b=m is off by the factor 1/p_n. | **yes** |
| C17-l | "almost surely determine … almost surely admit no completion … almost surely unique" | IMPRECISE | "Almost surely" means probability one. What is proved is probability ≥ 1−δ_n → 0 failure, and p_n → 0 (n=4, m=10: the conditional uniqueness is 0.74). Replace with "with probability tending to one" or "with high probability". | **yes** |
| C17-m | "restates the counting problem at this scale: estimating p_n within e^{o(N_n)} ⇔ estimating \|H_n\|" | CONFIRMED | Follows from C17-e when δ_n ≤ 1/2, which holds for large n uniformly in q ≥ C'/log n. The equivalence actually holds within a factor 4^{δ_n}. Cosmetic: at q=1 the identity is a tautology, and the content lies at q ≈ C'/log n. C' is not explicit, so the m at which p_n is informative is not explicit either; consider saying so. | no |
| C17-n | "no computational shortcut, since estimating p_n by sampling takes about 1/p_n trials" | IMPRECISE | Correct for naive Monte Carlo. The reason given rules out only that estimator. It also omits that each trial is itself a Hadamard-completion decision problem. Suggested: "It gives no computational shortcut: naive sampling needs about 1/p_n ≥ e^{(2log2−1)CN_n} trials, each of which asks whether a partial sign pattern has a Hadamard completion." | no |
| C17-o | notation in the new proof | IMPRECISE | "centre" (line 483) against "center" everywhere else. U_M clashes with U = U_R(W), G_M with the Gram matrix G, and the corollary's m with Stepaniants' m in §1 and the row length m in §§2–4. | no |
| R2-h01 | abstract optimality sentence | IMPRECISE | Mathematically matches Prop 1.4(ii): with fewer than cN_n/(2log2) cells, success is ≤ e^{−cN_n/2}. It answers the exam's scope point (uniform target, cells independent of the target). Cosmetic: "At orders with …", a per-order phrase, is paired with "probability bounded away from zero", an asymptotic notion that needs infinitely many such orders. Say "Along any infinite set of orders with …". | no |
| R2-h02 | "Blackthorn asks whether infinitely many orders have ≥ exp(cn²/log n) …" | CONFIRMED | Blackthorn txt line 2047: "Is log H(n) ≥ c n²/log n for some c > 0 at infinitely many orders n ≥ 2 with H(n) > 0?" | no |
| R2-h03 | abstract: "over orders where Hadamard matrices exist" | CONFIRMED | Matches Cor 1.6 (infinite N with H_n ≠ ∅). | no |
| R2-h04 | intro: b cells independent of target ⇒ \|H\| ≤ 2^b/p | CONFIRMED | Prop 1.4 with B=1. | no |
| R2-h05 | "Our bounds leave the true recovery threshold undetermined; of order N_n where Blackthorn's bound is attained" | CONFIRMED | Upper bound from Thm 1.1, lower bound from Prop 1.4(ii). | no |
| R2-h06 | table explanation (two sufficient rows, one hypothetical, one necessary) | CONFIRMED | Matches the table rows and Prop 1.3. The necessary condition is >n²/4. | no |
| R2-h07 | Prop 1.4(i): "sufficiently large n with H_n ≠ ∅" | CONFIRMED | The proof is unchanged and valid. Cosmetic: the conclusion log\|H_n\|=o(N_n) is implicitly over the same orders. | no |
| R2-h08 | Cor 1.5 "Let n ≥ 2" | CONFIRMED | Removes the log 1 = 0 denominator flagged by the exam. | no |
| R2-h09 | Jensen bound n²z log(e/z)/log n + n^{39/20}, z=min{1,(n+(n²−b)e_b)/n²} | CONFIRMED | f(d)=d log(en²/d) has f''=−1/d<0 and f'=log(n²/d) ≥ 0 on (0,n²]. With D''=max(n,D') ∈ [n,n²], E f(D'') ≤ f(E D'') ≤ f(min{n², n+(n²−b)e_b}) = n²z log(e/z). The n^{39/20} term passes through the expectation. Finite at e_b=0, which fixes the exam's point. | no |
| R2-h10 | "rational subspaces V ⊆ W" | CONFIRMED | Matches the definition of Φ_R before Lemma 2.3. | no |
| R2-h11 | "small potential increase and a small drop in minimizer dimension" | CONFIRMED | These are the two cheapness tests (Definition before Lemma 2.7). | no |
| R2-h12 | quotient rate O((u/R²)log(3mR²/u)) (Lemma 2.4) | CONFIRMED | Lemma 2.4 with r² = u: change vectors in {0,±1}^m with ≤ u nonzeros have norm ≤ √u, and 1 ≤ u ≤ m. | no |
| R2-h13 | "small once R² is large compared with log(em/u)" | CONFIRMED | log(3mR²/u) = log(3m/u) + 2 log R, and the 2log R/R² part is small automatically. "Small" means small relative to u; this is left implicit (acceptable for a Method paragraph). | no |
| R2-h14 | H_k counts sums with ‖y‖² ≤ ku | CONFIRMED | Matches the definition of Y_k and H_k (Section 3). | no |
| R2-h15 | "for u ≥ m^{9/10} and a sufficiently large"; display | CONFIRMED | These are Prop 3.1's hypotheses. 1+H_k(C') ≤ (1+C₂a^{-1/3})(1+H_{kc}(C)) is algebraically identical to (3.1). | no |
| R2-h16 | output lists on the left, input lists on the right | CONFIRMED | (3.1) bounds H_k(C') by H_{kc}(C). | no |
| R2-h17 | H₁=O(1) at a fixed stage such as t'=1; saving holds in aggregate | CONFIRMED | (4.2): η(1)=O(1), while η(t') ~ t'^{-1/2} for small t'. Code: first-stage anchors cost uA₀ each, and there are C₁₀(m/(A₀log m)+m^{9/10}) of them. Later anchors are indices into the preceding terminal lists. This answers the exam's OVERCLAIM. | no |
| R2-h18 | decoder description | IMPRECISE | Faithful to (M1)–(M8): predictions outside D are 0 or τ_iZ(j), corrections are at pivots, the rank bound comes from Lemma 2.9, and the other messages are entropy-bounded. Cosmetic: "a few pivot coordinates". There can be up to 4w pivots, more than the support size w of a member. The cost is small because errors are rare (the "corrections are cheap" step), not because pivots are few. Suggested: "corrects the values at pivot coordinates, at most 4w of them by a rank estimate, where errors are rare". | no |
| R2-h19 | "a controlled loss in log size yields a subfamily … passes the test with high probability" | CONFIRMED | Proof of Prop 3.1: log\|F\| ≥ log\|Y_k(C')\| − C₆w/a, and the type is bad with μ-probability ≤ β = a^{-3}. | no |
| R2-h20 | Lean scope sentence | CONFIRMED | Blackthorn txt lines 2049–2052: "formalizes every numbered result of Sections 2–5 except Remarks 2.5, 3.2, and 4.5, together with the existence direction of Theorem 1.1 of [20] used in Proposition 2.3"; axioms Classical.choice, Quot.sound, propext. The paper's wording is faithful. Note: Blackthorn says several Lean proofs take different routes from print. Theorem 3.1 counts short vectors by Gaussian mass in Lean, and Prop 4.1(1) has c₀=(log2)/48 in Lean against 1/2 in print. This is consistent with the Status paragraph's statement that the use of Step 3 in Lemma 2.7 is not covered by the Lean supplement. | no |
| R2-h21 | Remark 2.8: k=rank Γ, Δ=det Γ, case k=0 | CONFIRMED | Banaszczyk: λ_k(Γ)λ₁(Γ*) ≤ k. Weak stability of ΔΓ* gives λ₁(Γ*) ≥ 1/Δ. Then kΔ < m^{1/10}·m^{1/10} = m^{1/5} from the rank and covolume bounds in Lemma 2.7's proof. | no |
| R2-h22 | "Let m ≥ 2" before the anchor selection | CONFIRMED | Needed for log m > 0 in the cheapness threshold and in Lemma 2.10. | no |
| R2-h23 | "For t' ≥ 1 we have 2 ≤ R₀ < 2(e(1+log m))^{1/2} ≤ 2log²(3m)" | CONFIRMED | t' ≤ 2B₀ ⇒ e^{t'/4} ≤ (eA₀)^{1/2}, and A₀ ≤ 1+log m/10 < 1+log m. At m=2: 2.15 ≤ 3.21. The restriction to t' ≥ 1 is correct, since R₀=1 otherwise. | no |
| R2-h24 | Prop 5.2 tie-breaking toward 0 | CONFIRMED | x_c ∈ {0, −h_ic}, and the two values are 1 apart. An error needs a deviation ≥ 1/2, with ties counted as errors only when x_c ≠ 0. Bernstein with variance ≤ T and \|b_JY−x_c\| ≤ 2T gives 2exp(−(1/4)s/(2(T+2T/6))) = 2exp(−3s/(32T)), and s ≥ 120TL gives ≤ 2e^{−10L}. | no |
| GAP-1 | ratio is of order n/log³n | CONFIRMED | Lower bound in natural logs: log\|H_n\| ≥ (1/(4log2)+o(1)) n log²n. Upper bound: Cn²/log(3n). Ratio (4Clog2+o(1)) n/log³n. | no |
| GAP-2 | no better lower bound on powers of two in Blackthorn | CONFIRMED | Blackthorn §6 (lines 2020–2047) gives (1/4+o(1)) n(log₂n)² as its improvement of Stepaniants' 1/8. The (2m−1)!! refinement changes only lower-order terms (log₂(2m−1)!!/(2m) = (k−log₂e)/2 + o(1) per step against (k−1)/2). Prop 4.1(1) and Theorem 4.4 concern singular Grams and partial matrices, not Hadamard matrices. | no |
| GAP-3 | "known only" as a claim about the whole literature | UNVERIFIABLE | Only Blackthorn's survey was in scope. A safer phrasing: "the best bounds we know of differ by a factor of order n/log³n". | no |
| D-1 | numbering after the insertion | CONFIRMED | PDF: Corollary 1.7 (Random signs), Remark 1.8 (Noise). All references are \ref, and there are no "??" in the PDF text. | no |
| D-2 | abstract, table and §1.2 against Cor 1.7 | CONFIRMED | The abstract does not mention Cor 1.7. The table and the "threshold undetermined" sentence are unaffected and consistent. | no |
| D-3 | Organization paragraph | CONFIRMED | "Section 6 proves Theorem 1.1 and the results of Section 1.2". The proof of Cor 1.7 is in §6. | no |
| D-4 | Status paragraph now stale | IMPRECISE | It says "All of these reviews used AI systems from a single model family" and reports a single manuscript review that found "one repairable gap … and no other mathematical error". Since then a cross-family exam (inferred from the audit's own labelling) prompted the 22 corrections, including a domain fix (n ≥ 2 in Cor 1.5). Cor 1.7 is new and was not covered by the reviews the paragraph describes. Update the paragraph; it is already marked [Author: confirm]. | **yes** |
| D-5 | Prop 1.4(ii) "On N, Theorem 1.1 is optimal" against the narrowed abstract | CONFIRMED | Theorem 1.1 is uniform over targets, and a lower bound for a uniform target bounds any every-target guarantee. No inconsistency. | no |

## Notes for the author (not findings)

- The cross-family exam's 7 must-fix items (Cor 1.5 domain, front pigeonhole scope, Prop 1.4(i) domain, Method lattice rate, Method norm cap, Method per-anchor cost, Method decoding) are each addressed by a hunk in r2-corrections.diff. I found no correction that introduces a new mathematical error.
- The gap half-sentence is accurate. If the C17-k sentence is rewritten, keep it consistent with §1.2's existing use of "pigeonhole" for Prop 1.4.

## Coverage

Claims found: 47 (C17: 15; R2: 24; GAP: 3; D: 5). Claims checked: 47. IDs not reached: none.

```
R3-INCREMENTAL
claims: 47  checked: 47
wrong: 1  overclaim: 0  gap: 0  imprecise: 6  unverifiable: 1  confirmed: 39
must_fix: 3
verdict: FIXES-NEEDED
```
