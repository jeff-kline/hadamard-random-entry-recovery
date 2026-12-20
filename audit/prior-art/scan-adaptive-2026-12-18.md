# Prior-art scan: adaptive coordinate-query identification (2026-12-18)

Scanner: Sonnet. Search tools were web search snippets only. Full texts of the key papers were NOT read (one arXiv PDF fetch returned unreadable binary). Statements below are from secondary snippets and are marked as such.

| ID | source | statement checked | relation | evidence |
|----|--------|-------------------|----------|----------|
| P1 | Hegedus, COLT 1995, "Generalized Teaching Dimensions and the Query Complexity of Learning" (DOI 10.1145/225298.225311); https://mlanthology.org/colt/1995/hegedus1995colt-generalized | Binary case: log2|C| <= QC_MQ(C) <= XTD(C) log2|C| (as quoted by Hanneke 2024, https://proceedings.mlr.press/v247/hanneke24a/hanneke24a.pdf; Amin-Kearns-Syed COLT 2011 say O(XTD log|F|)). Improved O(XTD/log XTD * log|C|) form appears in Arunachalam's quantum-learning survey (https://homepages.cwi.nl/~rdewolf/publ/qc/sigact_arxiv.pdf), attribution to Hegedus unconfirmed. | WEAKER (and not comparable on its hypothesis) | Secondary snippets only. XTD is a max over partial assignments in {0,1}^M, not controlled by the union-bound hypothesis (which bounds only ordinary teaching sets of codewords: random p-set has size ~M*lambda). With XTD <= M and log|C| = O(M*lambda): O(M^2 lambda) at best; for Hadamard (M=n^2, lambda~C/log n) that is >= n^4/log^2 n, worse than trivial M=n^2 unless XTD is shown ~ O(log). No hypothesis in terms of weight enumerators. |
| P2 | Hellerstein, Pillaipakkamnatt, Raghavan, Wilkins, JACM 43(5), 1996, DOI 10.1145/234752.234755 | Snippet: related to a d_C * log|C|-type upper bound (garbled). | WEAKER / RELATED | Not read. Same shape as P1. |
| P3 | Balcazar, Castro, Guijarro et al. (general dimension); cited via https://arxiv.org/pdf/1205.4349 | ETD-type upper bounds on membership queries. | RELATED | Not read. |
| P4 | Bshouty et al., "Exact learning from an honest teacher that answers membership queries", https://arxiv.org/pdf/1706.03935 ; "Adaptive exact learning of decision trees from MQs" https://arxiv.org/pdf/1901.07750 | Relations of form ETD log ETD log|C| >= OPT_AD >= max(ETD, log|C|) (snippet). | WEAKER / RELATED | Snippet only. |
| P5 | Arunachalam survey (above) attributing Omega(max{ETD, log|C|}) lower bound to Hegedus Thm 3.1 | lower bound | RELATED | Consistent with candidate being non-trivial only if ETD small. Note candidate gives O(M lambda) which is >= log|C| here, consistent. |
| P6 | Mastermind / coin weighing (Shapiro-Fine), https://arxiv.org/pdf/2011.05921v3 (snippet) | adaptive and static minima match to constant factors for some query games | RELATED | Different problem; no code hypothesis. |
| P7 | Identifying codes (Cayley graphs, https://arxiv.org/pdf/1412.5830; https://arxiv.org/pdf/1405.7508) | adaptive vs nonadaptive search with balls | RELATED | Different query type. |
| P8 | Moshkov, decision trees / test theory (https://arxiv.org/abs/2201.04506, 2201.08225; Fund. Inform.) | depth of decision trees for identification, bounds in terms of problem parameters | RELATED | Snippets only; no code-distance hypothesis seen. |
| P9 | Nowak GBS (arXiv 0910.4397); Mussmann-Liang 2018; Dasgupta splitting index | Not fetched. Generalized binary search needs a split/neighborliness condition on the class, not a weight-enumerator condition. | RELATED (unverified) | Not read. |
| P10 | Senger et al. adaptive error/erasure decoding https://ar5iv.arxiv.org/html/1004.3372 ; Kiah-Vardy-Yao bee identification | channel decoding, not zero-error query identification | INCOMPARABLE | snippets |

## Hadamard-specific
Searches for adaptive / query-complexity identification of Hadamard matrices, defining sets, critical sets returned nothing relevant (only unrelated hidden-set learning arXiv 2409.06453 and quantum Hadamard search). Defining/critical sets (for Latin squares, designs) are classical teaching-set analogues (teaching dimension of a single object) and are NOT checked here: a defining set is a non-adaptive certificate, so it is at best the TD-type quantity (P1 notes TD <= ~M*lambda under the hypothesis by random-set argument). Not searched in the literature of Hadamard defining sets by name beyond one query.

## Fast-follow (after 1 Nov 2026)
gh search repos with three generic queries (codeword identification adaptive; teaching dimension weight enumerator; adaptive Hadamard entry queries): zero results. gh search code: no output. Web: nothing found posted after 1 Nov 2026 on this question. Weak evidence of absence (search engine is snippet-based, and 2609.* arXiv ids appear, so recent papers are indexed).

## Quantitative comparison (inference, labelled)
Under hypothesis log|C| = O(M*lambda). Known bounds are of the form XTD * log|C| (or /log XTD). Nothing found converts a weight-enumerator (union-bound) condition into O(M*lambda) for adaptive zero-error identification. The candidate beats the generic XTD*log|C| bound unless XTD = O(1)-ish. I could not exclude that a specialised treatment (e.g. teaching-dimension-based halving with weighted potentials, or Bshouty-type adaptive learning papers) already yields the result, because P1, P2, P4, P9 were not read in full.

## Unreached
- Full texts of Hegedus 1995, Hellerstein et al. 1996, Balcazar et al., Bshouty 1706.03935 / 1901.07750 (proof technique: is a potential/weight argument used?).
- Nowak GBS, Mussmann-Liang, Dasgupta splitting index: statements.
- Aigner/Katona search theory; adaptive group testing; erasure channel with feedback (zero-error capacity with feedback) literature.
- Moshkov test theory statements (unweighted-depth results vs code hypothesis).
- Literature on defining sets / critical sets of Hadamard matrices.
- Littlestone/halving derandomization with potentials.
- Targeted check: bound on XTD of a code under the hypothesis, and what Hegedus gives for Hadamard codes.

```
anticipated: none found
weaker_known: Hegedus 1995 O(XTD*log|C|) (and /log XTD variants); Hellerstein et al. 1996; Bshouty-type ETD*log|C| bounds -- all from secondary snippets
closest: Hegedus 1995 (XTD log|C|) and its refinements: same problem class (exact MQ learning of a finite class), but a different parameter, which does not follow from the union-bound hypothesis; derandomization-by-potentials is not visible there
unreached: full texts of P1-P4, GBS/splitting index, Aigner/Katona/group testing, feedback erasure literature, Hadamard defining-set literature, GitHub deep scan
verdict: CLOSE (no anticipation found, but the scan is snippet-level and the key exact-learning papers were not read in full; resolve by reading Hegedus and Bshouty 1706.03935/1901.07750 before claiming novelty)
```

---

# Pass 2 (full text)

PDFs fetched with curl into a scratch directory and read with pdftotext. Read: Bshouty survey 1706.03935 (Sec. 2.1, Lemma 3 and open problems), Bshouty-Haddad-Zaknoon 1901.07750 (abstract only), Bshouty-Makhoul 1802.00233 (abstract, intro, definitions), Goschin 1205.4349 (Def. 8, Thm 8), Nowak 0910.4397 (abstract, Thm 1, defs), Goldman-Kearns teaching.pdf (header only). Not obtainable free: Hegedus 1995 and Hellerstein et al. 1996 (restated via the Bshouty survey and Goschin instead). Dasgupta 2005: NIPS PDF URL fetched as HTML, so only secondary description (arXiv 1702.08553, 1410.0996 snippets).

Notation: ETD(A) = max over h in {0,1}^m of the min |S| such that at most one a in A agrees with h on S (Bshouty-Makhoul Sec. 2.3, same as Bshouty survey).

## Per-hit table

(a) deterministic worst-case exact-identification query count? (b) parameter implied by max_x sum_{y!=x} e^{-lambda d(x,y)} <= 1/2? (c) potential / weights / conditional-expectation argument on the version space?

| ID | source | statement checked (from full text) | a | b | c | relation |
|----|--------|-----------------------------------|---|---|---|----------|
| F1 | Bshouty survey, arXiv 1706.03935, Lemma 3 (credited to Moshkov, with a new proof); https://arxiv.org/pdf/1706.03935 | "OPT_AD(C) <= ETD(C)/log ETD(C) * log|C| + ETD(C) <= 2 ETD(C)/log ETD(C) * log|C|" and "OPT_AD(C) >= max(ETD(C), log|C|)". Tight in general (Moshkov's class C_{t,l}: OPT = Omega(ETD/log ETD * log|C|)). | yes, deterministic worst case | NOT directly (see ETD bound below: hypothesis gives ETD <= 8*lambda*M, so yes after a derivation) | Partly: version-space size |C_i| is the potential; each round either a query shrinks |C_i| by factor (1-eps), or one queries a specifying set of h = Majority(C_i), which shrinks |C_i| or finishes. Counting argument, no weights over pairs and no conditional expectations. | WEAKER. Under hypothesis with ETD <= 8 lambda M and log|C| <= O(M lambda) (as given in the brief) it yields O((M lambda)^2/log(M lambda)), not O(M lambda). Hadamard: about n^4/log^3 n, worse than trivial n^2. |
| F2 | Bshouty-Makhoul, arXiv 1802.00233 / ISAAC 2018; https://arxiv.org/pdf/1802.00233 | Moshkov: ETD lower bound for depth, and exponential-time algorithm with (2ETD/log ETD) log n queries. Greedy balanced-split (AMMRS) algorithm is a polynomial-time (ln 2)*DEN(A)-approximation, DEN(A) <= ETD(A)+1; no better ratio than (1-o(1))ETD unless P=NP. | yes (approximation of OPT) | no | Greedy halving; DEN is a combinatorial density, no pair-weight potential. | WEAKER. Gives depth <= (ln 2) DEN * OPT <= O(M lambda * OPT); OPT unknown (<= M), so no O(M lambda). Does not claim OPT = O(ETD) in any regime. |
| F3 | Goschin, arXiv 1205.4349, Def. 8, Thm 8; https://arxiv.org/pdf/1205.4349 | max{TD, C^0} <= ETD <= max{TD, C^0}+1 (TD teaching dimension, C^0 non-membership certificate complexity); restates Hegedus 1995 ETD definition. | no (relates measures) | n/a | no | RELATED (confirms Hegedus's ETD definition and that ETD bounds MEMB from below). Hegedus 1995 itself not opened. |
| F4 | Bshouty survey open problems 2.1, 2.2 | 2.1: "find some conditions on C for which tighter bounds can be obtained" than 2ETD/log ETD * log|C| >= OPT_AD >= max(ETD, log|C|). | n/a | n/a | n/a | RELATED and useful: the field lists "conditions on C giving tighter bounds" as OPEN (2017 survey). The candidate is such a condition. Check later surveys for it. |
| F5 | Nowak, GBS, arXiv 0910.4397, Thm 1 | If (X,H) is k-neighborly, GBS terminates after at most ceil(log N / log(1/lambda)) queries, lambda = max{(1+c*)/2, (k+1)/(k+2)}. | yes (noiseless) | no: needs k-neighborliness (equivalence classes of hypotheses connected under single-query flips) and coherence c* (a distribution on queries with bounded bias on every hypothesis). For a code with min distance >= 2 the 1-neighborhood graph is disconnected, so not neighborly. | GBS is greedy halving, analysis by version-space-size potential. | INCOMPARABLE. Different hypothesis; gives O(log N) when it applies (stronger conclusion, far stronger hypothesis). |
| F6 | Dasgupta, splitting index (NIPS 2005), via secondary sources (arXiv 1702.08553, 1410.0996 snippets) | rho-splitting of edge sets of far-apart hypothesis pairs; label complexity ~ (d/rho) polylog. | no (PAC/approximate identification, distribution-based) | no | edge-splitting potential on pairs of hypotheses | INCOMPARABLE / RELATED. Not opened in full text. |
| F7 | Hegedus 1995; Hellerstein et al. 1996 | not obtainable free; statements taken from F1, Goschin and Hanneke 2024 | | | | See pass 1. |
| F8 | Goldman-Kearns teaching dimension (teaching.pdf) | header only | | | | RELATED, not needed. |
| F9 | Bshouty-Haddad-Zaknoon 1901.07750 | learns decision trees of depth d with membership queries (adaptive); about function classes, not code identification | yes | no | not examined | INCOMPARABLE (abstract only). |
| F10 | Exponential-cost GBS, arXiv 1002.4019 (snippet only) | greedy minimizing log_lambda(sum pi_i lambda^{d_i}) | | | exponential potential | RELATED, unread. Same flavor (exponential potential) but for expected cost with a prior. |

## ETD under the hypothesis (my derivation, hand-checked, not machine-verified)

Claim: if max_x sum_{y!=x} e^{-lambda d(x,y)} <= 1/2 then ETD(C) <= 8*lambda*M (for lambda*M >= a constant; ETD <= M always).

Proof sketch. Fix any h in {0,1}^M. Let x* be a codeword nearest to h. For any y != x*, d(x*,y) <= d(x*,h)+d(h,y) <= 2 d(h,y). Put each coordinate into S independently with probability p = 1 - e^{-2 lambda} <= 2 lambda. Then
E[#{y != x* : y agrees with h on all of S}] = sum_y (1-p)^{d(h,y)} = sum_y e^{-2 lambda d(h,y)} <= sum_y e^{-lambda d(x*,y)} <= 1/2.
So P(some rival y != x* agrees with h on S) <= 1/2 by Markov. Also P(|S| > 4pM) <= 1/4 (Markov). With probability >= 1/4 there is S with |S| <= 4pM <= 8 lambda M that leaves at most the single codeword x* consistent with h. So ETD(C,h) <= 8 lambda M for every h.

Tightness example (shows ETD can be Omega(M lambda / log(M lambda)), not O(1)): take h = 0, k >= 1, N = floor(M/k), disjoint blocks D_1..D_N of size k, codewords x_j = indicator of D_j. Pairwise distance 2k. Hypothesis holds with lambda = ln(2N)/(2k), so M lambda ~ N ln(2N)/2. Any S leaving at most one x_j consistent with h = 0 must meet at least N-1 of the blocks, so ETD >= N-1 ~ 2 M lambda / ln(2N). So ETD is Theta(M lambda) up to at most a log factor, and cannot be Theta(M) when M lambda = o(M) (the upper bound rules that out).

Consequence for known bounds under the hypothesis: Moshkov/Hegedus bound = O((M lambda / log(M lambda)) * log|C|), and the lower bound is OPT >= max(ETD, log|C|). The candidate O(M lambda) is therefore a factor ~ (log|C|)/log(M lambda) better than the best generic bound when log|C| = Theta(M lambda), and it matches the generic lower bound max(ETD, log|C|) up to the log in the tightness example. It is NOT implied by any bound I read.

## Why the generic bound loses (inference)
Moshkov's algorithm pays a full specifying set (size ETD) per failed halving round, and the number of failed rounds is up to log|C|/log(1/eps). The candidate's phases shrink the diameter of the version space, so specifying sets get cheaper (the hypothesis is applied to the surviving set, and fewer rivals remain). No source I read does this; the Bshouty survey lists "conditions on C for tighter bounds" as an open problem (2.1).

## Still unreached after pass 2
- Hegedus 1995 and Hellerstein et al. 1996 full texts (no free copy found); Hegedus's proof technique unverified beyond the restatements.
- Moshkov's own papers (Russian-language and Fund. Inform. originals cited as [158,208] in the survey); the restatement is via Bshouty.
- Dasgupta 2005 full text; Mussmann-Liang 2018.
- Bshouty 1901.07750 beyond the abstract; arXiv 1002.4019 and 2201.08225 beyond snippets.
- Later surveys (2018-2026) that might answer open problem 2.1; adaptive group testing / feedback-erasure literature; Hadamard defining-set literature.
- Fast-follow scan beyond the three generic gh queries.

```
anticipated: none
weaker_known: Moshkov/Hegedus OPT <= 2 ETD/log ETD * log|C| (read in Bshouty survey Lemma 3); AMMRS greedy (ln 2)*DEN approximation (Bshouty-Makhoul). Under the hypothesis ETD <= 8*lambda*M, so these give O((M lambda)^2/log(M lambda)); Hadamard ~ n^4/log^3 n > n^2
closest: Bshouty survey Lemma 3 (Moshkov): same problem (worst-case decision-tree depth for identifying an element of A subset {0,1}^m), same halving-plus-specifying-set skeleton, but parameter ETD*log|C| rather than a weight-enumerator condition; survey open problem 2.1 asks for exactly such tighter-bound conditions
unreached: Hegedus 1995 and Hellerstein 1996 full text, Moshkov originals, Dasgupta full text, later surveys, group testing/feedback erasure literature, Hadamard defining-set literature
verdict: CLEAR on the sources actually read (no read source implies or approaches O(M lambda)); residual risk is the unread Hegedus/Hellerstein/Moshkov originals and post-2018 literature, so state novelty relative to Moshkov/Hegedus, not as absolute
```
