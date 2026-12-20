# Prior-art follow-up scan: adaptive identification from a per-target random-sample condition (2026-12-19)

Scope: gaps left by the earlier scan (Moshkov/Hegedus via Bshouty survey 1706.03935): original Hegedus/Moshkov statements, post-2018 work, group testing, active learning, GitHub.
Queries used only generic terms (binary code, extended teaching dimension, membership queries, adaptive vs nonadaptive).

## Verdict: CLEAR (within accessible coverage; see "Not accessed")

No source found proving, or implying, the claim: for a binary code X with, for all x, sum_{y!=x}(1-p)^{d(x,y)} <= 1/2, a deterministic adaptive strategy identifies every x with O(p*l) queries. No source gives OPT = O(ETD + log|C|) or OPT = O(size of a random identifying set).

## Sources read (full text via pdftotext unless noted)

| Source | What it proves | Relation to claim |
|---|---|---|
| Bshouty & Makhoul, "On Polynomial time Constructions of Minimum Height Decision Tree", ISAAC 2018, arXiv 1802.00233, Sec. 1, Lemma 4, Lemma 7, Lemma 8 | OPT(A) >= max(ETD, log|A|) (Lemma 4). Moshkov upper bound OPT <= ETD + (ETD/log ETD) log n (Lemma 8, citing Moshkov [10,13]). Moshkov's example: n-set A_E with ETD=E and OPT = Omega((E/log E) log n), so Lemma 8 is tight. DEN(A) <= ETD+1; ETD <= ln|A|*DEN+1 (Lemma 7). | Weaker: only the (ETD/log ETD) log n bound. The tight example shows OPT = O(ETD + log|C|) is FALSE for general classes, so any proof of the claim must use the per-target random-sample hypothesis, which is stronger than a bound on ETD. Whether Moshkov's example satisfies the hypothesis is not checked here. |
| Goschin, "From Exact Learning to Computing Boolean Functions and Back Again", arXiv 1205.4349, Sec. 5, Def. 8, Thm 8, Cor. 3 | Defines ETD (Hegedus); max{TD, C0} <= ETD <= max{TD, C0}+1; ETD lower-bounds MEMB. | Weaker (lower-bound/structure only; no upper bound of order ETD). |
| Arunachalam, Gilani, Mande, "Optimal Quantum-Classical Separations for Exact Learning", arXiv 2609.38073 (29 Sep 2026), Sec. 1.3.2, Thm 1.6, Thm 4.12, Prop 4.8 | Cites [Heg95, Mos82]: D(C) = O((ETD/log(ETD+1)) log|C|). New: fractional ETD, fETD <= ETD, and a RANDOMIZED bound R(C) = O((fETD/log(1+fETD)) log|C|). Also Sec. 1/1.1: deterministic class with D = Omega(Q^3 log N), matching Servedio-Gortler. | Weaker: still has the log|C|/log factor; randomized only. Note: the hypothesis implies fETD <= p*l/ln 2 (weights w_i = p/ln2 are feasible: a rival at distance d with (1-p)^d <= 1/2 has d >= ln2/p). That is our inference, not in the source. Their bound then still gives about (pl/log pl) log|X|, not pl. |
| Hanneke, "The Star Number and Eluder Dimension", COLT 2024 (PMLR 247), Thm 7 | log_|Y|(|C|) <= QC_MQ(C) <= XTD(C)*L (L = log-type term, following Hegedus). | Weaker (multiplicative XTD*L). |
| Durdymyradov & Moshkov, "Bounds on Depth of Decision Trees Derived from Decision Rule Systems", arXiv 2302.07063, Thm 1 | Depth of trees for rule-realizability problems vs (n, d, k); depth equals n in most regimes. | Unrelated problem (finds realizable rules for arbitrary inputs). No O(local parameter) result. |
| Wang & Dughmi, "Sample Complexity of Active Learning with Membership Queries", arXiv 2609.27241 | PAC/statistical sample complexity with synthesized queries; sufficient conditions, conjectures. | Unrelated (error-rate setting, no exact identification bound). |
| Arunachalam et al. via 2609.38073 Sec. 1.3.2 | Lists [Heg95, BCG02, BM18, Han24] as the ETD-based upper-bound literature. | Confirms the literature set; none listed gives O(ETD+log|C|). |
| Search snippets only (not read in full): Bshouty arXiv 1901.07750 (adaptive decision-tree learning), Bshouty-Costa juntas 1706.06934, Hanneke 2007 "Teaching dimension and the complexity of active learning", Dasgupta splitting index (NIPS 2005), group-testing derandomization 1010.0433, adaptive identifying codes (DMTCS 574), codebreaker games 2203.09496, relaxed LDC lower bounds 2611.04678 | Various. Per snippets: Hegedus bound matches Dasgupta splitting-index bounds in the realizable case (log factor); group testing results are for k-sparse hidden sets, not codeword identification by coordinates. | No statement matching the claim seen; not read in full, so not counted toward CLEAR. |

## GitHub
`gh search repos` for "extended teaching dimension" and "membership queries"+"teaching dimension" returned nothing relevant; `gh search code "extended teaching dimension"` returned only abstracts/notes of papers already above (Camilleri-Jamieson et al. NeurIPS 2021 interactive learning via ETD, computationally efficient algorithms; sample bounds in terms of ETD and haystack dimension, still ETD-multiplicative), plus unrelated notes. No repository with an O(ETD+log|C|) or per-target-random-set derandomization result.

## Not accessed
- Hegedus COLT 1995 full text (ACM link returned an HTML stub; mlanthology has metadata only). Its content was taken from secondary statements (Bshouty-Makhoul Lemma 8, Arunachalam et al. Sec 1.3.2): OPT <= ETD + (ETD/log ETD) log|C|.
- Moshkov's originals ("On conditional tests", Dokl. 1982; Problemy Kibernetiki) -- Russian, not retrieved; relied on Bshouty-Makhoul's restatement incl. the tightness example.
- Balcazar-Castro-Guijarro JCSS 2002 (AIdim), Servedio-Gortler SICOMP 2004: only abstracts/snippets seen; both are in terms of abstract dimensions with log-type factors per Arunachalam et al.
- Group-testing and active-learning papers above marked snippet-only.

## Caveats
CLEAR means nothing found in accessed text, not proof of absence. Closest sources (Hegedus/Moshkov bound, fractional-ETD randomized bound) are weaker by a factor of about (pl)/log(pl) times log|X|/(pl). Moshkov's tight example shows the claim cannot follow from an ETD bound alone, so it genuinely uses the stronger hypothesis.

## arXiv:2609.38073 (Arunachalam–Gilani–Mande, v1 29 Sep 2026), read via web-fetch (verbatim quotes), 19 Dec
Thm 4.12: R(C) = O(fETD(C) log|C| / log(1+fETD(C))), randomized (Yao + truncation), membership queries; fETD =
fractional ETD (LP relaxation, fETD ≤ ETD). Paper calls it a fractional analogue of Hegedűs/Moshkov's deterministic
D(C) = O(ETD log|C| / log(ETD+1)). No round counts. Keeps log|C|. Not a deterministic bound of our form (cost K p ℓ
under (2), no log|C|); not prior art against Thm 1.9; directly relevant to Remark 7.3 as contemporary related work.
Recommendation: cite in Remark 7.3 (one sentence).
