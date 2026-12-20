# Second-application probe: ledger

## Lane A (Opus): candidate DT_d (depth-d decision trees, exact learning with membership queries)
Claim: Theorem 1.9 ⇒ OPT_AD(DT_d) = O(d·2^d·log n), ≤ (d+2)² rounds.
Coordinator checks (19 Dec):
- Bshouty survey arXiv 1706.03935: Theorem 8 (pdf p. 39) Ω(2^d log n) ≤ OPT_AD ≤ OPT_NAD ≤ O(d 2^{2d} log n);
  upper bound via DT_d ⊕ DT_d ⊆ DT_2d and Lemma 5(3) (nonadaptive union-bound route). Open Problem 6.1 (printed
  p. 59): "Close the gap between the lower and upper bound." VERIFIED in the PDF.
- Re-derivation: Δ = 2^{n−d} (F₂-degree ≤ d); counting lemma by root split with a_r(0) ≤ 1 (two functions within
  < half the min distance of F would be < Δ apart) and step 2 + 2n(k+1)A^k ≤ (6nA)^k; shell sum gives (2) at
  pℓ = O(d 2^d log n). Holds in the coordinator's sketch; NOT yet independently audited.
- Lane A did not check the 2019 ALT paper's citations for later improvements.
Pending: cold exam (exam-dtd.md, Opus); prior-art scan (prior-art-dtd.md, Sonnet). Lane B still running.
- Author (19 Dec): approves adding the DT_d subsection after Remark 7.3 IF the cold exam and the prior-art scan come
  back clean. Clean = exam Stage 2 VERIFIED (or GAP with a verified repair) and prior-art verdict OPEN; otherwise report.
- Prior-art scan (Sonnet, prior-art-dtd.md): deterministic OPEN-AS-OF arXiv 2108.04587 (Aug 2021); coverage gaps:
  Semantic Scholar 429, Google Scholar unreachable, 3 citing works unread, later survey revisions unchecked.
- Coordinator check (arXiv abstracts via fetch, 19 Dec): 1901.07750 (Bshouty, Haddad-Zaknoon, 23 Jan 2019):
  prior Feldman randomized Õ(2^{2d}) log n; Kushilevitz–Mansour deterministic 2^{18d+o(d)} log n; this paper
  randomized poly-time Õ(2^{2d}) + 2^d log n, deterministic poly-time 2^{5.83d} + 2^{2d+o(d)} log n.
  2108.04587 (10 Aug 2021): testing results; no depth-d learning count in the abstract.
  ⇒ Claim must be scoped: deterministic adaptive query complexity (not running time). Randomized Õ(2^{2d}) + 2^d log n
  is incomparable with O(d 2^d log n): ours is smaller when log n ≲ 2^d/d (up to the Õ factors), the randomized one when log n ≫ 2^d.
- Cold exam (Opus, exam-dtd.md): STAGE 1 NOT-BROKEN, STAGE 2 VERIFIED; constant p = 2^{t+1−m}(t ln 6m + ln 4);
  enumeration d ≤ 3 small n: Δ = 2^{n−d} exactly, ball counts far below the lemma. Author's condition met.
- Coordinator proof (written into the paper): induction over m' ≤ m with fixed A_t = 2(6m)^t (needed: at m' = 0 the
  bound with 6m' would be 0); k = 0 from the distance claim; k_b = ⌊2^t μ_b⌋; 1 + 2m(k+1) ≤ (6m)^k.
- Paper: Lemma 7.4 (counting), Corollary 7.5 (O(t2^t log m), (t+2)² rounds), comparison paragraph; intro §1.3
  paragraph; abstract sentence (+23 words, 270 total — author may trim); Earlier work; Organization; Status; bib BHZ.
  Notation t (depth), m (variables), since d, n are taken. Build 21 pp, 0 overfull, 0 undefined. Audit pending (r8).

## Lane B (Opus): ROUNDS-GAIN leads only (not added to the paper)
- B1 hidden matchings, edge-detecting queries (coordinates = query edge sets of density n^{-1/2}; ℓ/Δ ≈ 16n):
  (2) at pℓ = 16n ln(6n²) (hand proof in lane-B.md, NOT independently checked) ⇒ O(n log n) deterministic queries in
  (log₂n+6)² rounds vs ~n rounds for the deterministic (1+o(1)) n log₂ n algorithm; ABKRS 2004 §9 open problem.
  Deciding check unread: Angluin–Chen JCSS 74(4) 2008 deterministic O(m log n) — round count (PDF 403). Extends to
  max-degree D (B2, Hamiltonian cycles; comparison round count unread).
- B3 threshold group testing without gap: (2) numerical only; ROUNDS-GAIN needs log n ≫ log² d; folklore may close it.
- FAILS/NO-GAIN with stated killers: general m-edge graphs, hypermatchings, Latin squares, STS/designs, S_n,
  classical GT, linear/Z4-linear codes, random nonlinear codes, unknown-d GT, constrained GT, identifying codes.
- Coordinator decision: DT_d (query improvement on Open Problem 6.1) is the second application; B1/B3 kept as leads.
- Angluin–Chen JCSS 74 (2008) 546–556 (author-supplied PDF; coordinator read, 19 Dec):
  p. 547: "Beigel et al. [6] describe an 8-round deterministic algorithm for learning matchings using O(n log n)
  queries" ⇒ B1 (matchings) is NO-GAIN (ours: O(log² n) rounds). p. 549 (after Thm 3.5's proof): the deterministic
  O(m log n) algorithm for all graphs "can be parallelized into O(log² n) non-adaptive rounds" ⇒ B2 (bounded degree,
  Hamiltonian cycles) at best NEW-ROUTE. Lane B's lead is closed. B3 (threshold GT) remains an unverified lead.
