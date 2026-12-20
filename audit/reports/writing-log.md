# Writing log — "Counting Hadamard matrices near a sign matrix" (pre-doc-release draft)

Draft written 18 December 2026 from the frozen round-2 inputs (`INPUTS-2026-12-18.sha256`:
private-notes/1.md lines 1–3252, private-notes/2-4, Blackthorn 2612.00850v1 text).
Status: DRAFT. Title, abstract and prose are not author-approved. The manuscript itself has not
been audited; the round-2 audit (audit/r2-cross-family/LEDGER.md)
checked the notes, not this text.

## Scope decisions (minimal paper)
- Kept: Theorem 1.1 (local count), Corollary 1.2 (recovery), Proposition 1.3 (pigeonhole, both
  directions), Corollary 1.4 (prediction inequality, notes (131)), Remark 1.5 (noise).
- The author's key idea is stated in the abstract, the §1.1 table and Proposition 1.3: recovery
  from o(n²/log n) entries for a positive fraction of targets would improve Blackthorn's bound,
  and at positive-rate orders O(n²/log n) is optimal.
- Omitted on purpose: §§1–37 candidate theorems (masks, inverse theorems, corner completion,
  trades classification, O–W Question 3, minimum trades), §§39–41 superseded ladders, §43 one-bit
  criterion (post-freeze, unaudited), minimum-observed-distance and adversarial decoding.

## Source map (paper → notes)
Numbering note (r1 audit): in the compiled PDF, the items below called Lemma 2.6, 2.7, 2.8 are Lemma 2.7 (cheap
projections), 2.9 (rank), 2.10 (anchors); "Prop 3.2" is Proposition 3.1; "Lemma 3.3, 3.4" are Lemmas 3.2, 3.3.
| Paper | Notes |
|---|---|
| Lemma 2.2 | Blackthorn Prop 2.3 (2.1), verbatim form |
| Lemma 2.3 | Blackthorn §3 setup; notes §38.1 bullets 1–2 |
| Lemma 2.4 | notes (95); private-notes/2.md (2); generalized to affine classes as in §42.6 bullet 1 |
| Lemma 2.6 | notes §38.1 bullet 3 (ν_m); Blackthorn Step 3 third bullet |
| Remark after 2.6 | round-2 auditor B opportunity (transference) |
| Lemma 2.7 | notes (105), §41.3, §42.3 rank bound |
| Lemma 2.8 | notes (96), stated for any fixed law and threshold ε (ledger cosmetic fix 1) |
| Prop 3.2 | notes (123), §42.1–42.4 |
| Lemma 3.3, 3.4 | notes §42.1 minimax, §42.2–42.3 experiment and decoding |
| Thm 4.1 | notes (130): §41.4 schedule + §42.5 depth summation |
| Remark 4.2 | private-notes/2.md (1) (direct localization) — sketch only |
| Lemma 5.1 | notes §35.1 / private-notes/4.md "Sampling and distance" |
| Prop 5.2 | private-notes/3.md (S) |
| Proof of Thm 1.1 | notes §38.5, §41.5; private-notes/2.md §3 |
| Cor 1.2 | notes §42.5 end, §38.5 |
| Prop 1.3 | new in this draft (pigeonhole; elementary) |
| Cor 1.4 | notes §42.6 bullet 4, eq. (131) |
| Remark 1.5 | private-notes/4.md noise paragraph; §42.6 bullet 3 |

## Changes relative to the notes (each needs a check)
1. Lemma 2.8 is stated and proved for an arbitrary fixed law and threshold (the notes cite §38.2).
2. "a ≥ a_0" is shown to force m ≥ e^{10(a_0−1)} (notes implicit).
3. Theorem 4.1: per-stage anchor counts carry an explicit m^{9/10} term; costs of the m^{9/10}
   terms summed explicitly (m^{9/10}·u·log^{1/2} m). The notes absorbed them.
4. Theorem 4.1 base estimate includes the fibre cost (ν_m + log(2t+2))/u explicitly.
5. Closing-round cost formula re-derived (notes §41.4 last paragraph).
6. Noise threshold made explicit: q(1−2η)² ≥ 8C/log n, failure ≤ n² e^{−q(1−2η)² n/8}.
7. Corollary 1.4 consequence: e_b ≥ c/(2C) once b ≤ cN_n/(4 log 2) — re-derived here.
8. Recovery stated for each fixed target, q ∈ [C'/log n, 1], failure ≤ n² e^{−qn/2}, C' = 2C.

## Flags for the author / next audit
- F1 Title provisional. Alternatives: "A local form of Blackthorn's bound on Hadamard matrices";
  "Hadamard matrices from O(n²/log n) random entries".
- F2 Tao, CPC 19 (2010) 603–639: volume/pages from memory; verify before release.
- F3 [BlLean]: the README claims Prop 2.3 and LRR existence are formalized; not replayed.
- F4 Lemma 2.6 is proved by reference to Blackthorn's Step 3. For self-containment consider writing
  out the transference version (O(m^{1/2} log m)), which needs only weak stability + Banaszczyk.
- F5 Remark 4.2 (direct localization) supports table row 1 and the Cor 1.4 comment; it is a sketch.
  Drop the row if an auditor objects.
- F6 Constants: C_2 in Prop 3.2 absorbs both the inequality constant and the anchor-count constant;
  C_7–C_10 in Thm 4.1 depend on D_* (absolute). An auditor should confirm no constant depends on
  the level, the stage, or m.
- F7 Hoeffding 1963 Theorem 4 (sampling without replacement) cited for the noise remark.
- F8 No efficient decoder; target preselected; one sample not claimed for all targets.
- F9 README with "What is new" not yet written; no git repo initialized.

## Build
`make paper PDFLATEX=/opt/local/bin/pdflatex` → paper/main.pdf (13 pages, no overfull boxes,
no undefined references at last build).

## Revision after manuscript audit r1 (18 Dec 2026)
See audit/r1-manuscript/LEDGER.md. F2 (Tao) resolved; F6 (constants absolute) confirmed by axes A and B; F7 cited
without theorem number. Prop 5.2 rounding gap repaired. Status/Role of AI rewritten with author-confirm markers.

Title changed 18 Dec 2026 (author request: match abstract): "A Hadamard matrix is determined by a vanishing fraction of its entries". Previous: "Counting Hadamard matrices near a sign matrix".

## Additions 18 Dec 2026 (author-approved, from an external suggestion)
- Proposition 1.3 "All targets at once" (n^2/4 lower bound for simultaneous recovery; proof in Section 6) and a fourth table row.
- Corollary "Counting is prediction" (equivalence; (b)=>(a) is Cor 1.4, (a)=>(b) chain rule; proof in Section 6) and one abstract sentence.
Both are NEW mathematics, checked by the coordinator only; they must go into the next audit or the cross-family exam.

## Intro restructure 18 Dec 2026 (author request)
Recovery stated first as Theorem 1.1 (was Cor 1.2); local count is Theorem 1.2 (main technical result); Section 1.2 "Recovery, counting and prediction". Added context paragraph (question, dependence of entries, counting history, pigeonhole link) and a matrix-completion sentence citing Candes-Recht (metadata Crossref-checked). New unverified-by-audit prose claims: Hadamard orders are 1, 2 and multiples of 4; any n-1 rows determine the last up to sign.

## 18 Dec 2026 (late): cross-family corrections and Corollary 1.7
- Applied the r2 (Codex) corrections; see audit/r2-cross-family/LEDGER.md. Commit dad4328.
- Added Corollary 1.7 "Random signs" (label cor:signs) with proof in §6, author-approved. The noise remark moved
  from 1.7 to 1.8. The idea came from a relayed suggestion. Before writing, the coordinator checked it and
  corrected two claims:
  - "the constant matters": at C' = 2C we already get p_n ≤ exp(−(2log2−1)C N_n);
  - "could settle the counting question": it is only a restatement, not a handle.
  Proof: P_M ⊇ unique patterns ⊇ restrictions of uniquely determined H, plus Theorem 1.1 in the uniform-set
  model.
- NOT audited: Corollary 1.7 and the r2 correction text.
- Intro: added "so on powers of two, log|H_n| is known only up to a factor of order n/log^3 n" (author-approved; ratio (n^2/log n)/(n log^2 n), Stepaniants bound holds only on powers of two).
- r3 incremental audit applied (see audit/r3-incremental/LEDGER.md); Status paragraph updated for second model family.

## 2026-12-18 (late)
- Author approved: BLW citation; §69 cold exam + prior-art scan; Lean proof routes.
- c45753e: Earlier work cites Bodkin–Liebenau–Wanless (Discrete Math. 343 (2020) 112035), checked against
  arXiv:1908.01267v2 Theorem 1 (pp. 1–2): almost all A(s,t) matrices have no defining set smaller than
  λmn − O(m^{7/4+ε}). Added: every Hadamard matrix of large order has a defining set within H_n of size
  O(n²/log n), from Theorem 1.1 (failure probability < 1 for one fixed target). Build 16 pp, 0 overfull, 0 undefined.
- §69 exam launched: audit/r4-adaptive/ (packet-statement.md, proof.md = private-notes/1.md 5563–5673,
  inputs.sha256). Opus two-stage cold exam; Sonnet prior-art scan -> audit/prior-art/scan-adaptive-2026-12-18.md.
- d7d30a5 (author-approved option 1): adaptive identification. New §1.3 (Thm 1.9 general codes, Cor 1.10 Hadamard),
  new §7 (Lemma 7.1 sampling along walks, strategy (a)-(c), Lemma 7.2, proofs, Remark 7.3 vs Hegedűs–Moshkov ETD bound
  via Bshouty survey Lemma 3), abstract +2 sentences, intro +1, table row, Earlier work +1, Organization, Status, bib Bs.
  Written by the coordinator from §69/§69.5 (r4 VERIFIED), re-derived; constants K = 1250 (621λℓ), threshold n ≥ 21
  (n²e^{-n/log n} ≤ 1/2 checked numerically for 21 ≤ n < 2·10^5). 20 pp, 0 overfull, 0 undefined.
  Existing numbering unchanged (1.1–1.8 etc.). r5 incremental audit launched (Opus): audit/r5-adaptive/.
- 9588f54: abstract replaced by the author's compromise (237 words) with 4 scope fixes (among H_n; every large order; orders where H_n exist; n×n center, n ≥ 2). Not yet audited.

## 19 Dec 2026: formal verification of Theorem 1.9 mentioned (author adopted the relayed review's suggestion)
- §1.3: one sentence pointing to the Lean proof. Status: Theorem 1.9 formalized (Δ any positive lower bound,
  K = 1188, standard axioms, no unproved dependency); Props 1.3, 1.4 in full; Thm 1.2 not; Thm 1.1 and Cors
  1.5, 1.6, 1.7, 1.10 take it as a hypothesis. Verified against: CI 50463893797 axiom lines; Final.lean
  `refine ⟨1188, ?_⟩`; import-closure grep of Adaptive/Theorem.lean; `LocalCountBound` hypotheses in
  Statements.lean/RandomSigns.lean (count_iff_predict and count_of_predict are conditional; predict_of_count
  is not). Build: 20 pp, 0 overfull, 0 undefined. Not yet audited.

## 19 Dec 2026: relayed manuscript review, six small corrections (author: apply if correct)
All checked against the text before editing:
- Abstract: fixed-set bound qualified "At every order admitting a Hadamard matrix" (false vacuously otherwise;
  Prop 1.3 assumes existence; true at n = 1 too). "half a competing codeword" → "an expected number of competing
  codewords at most 1/2".
- Cor 1.7 proof: δ_n ≥ 1 case stated as trivial before the step that multiplies by 1 − δ_n.
- (7): "nearest neighbour of any codeword" was wrong (it may lie farther than Δ); now a pair at distance Δ.
- Remark 7.3 + Earlier work: Bshouty Lemma 3 (p. 20) is stated for any class; the expression needs ETD ≥ 2.
  Remark says so; asymptotic denominator log(2+pℓ) (both places). Reviewer's "handle ETD = 1 separately" not
  needed beyond the restriction.
- Prop 3.1: "x ∈ 𝒞_i that satisfy … and are R-cheap …" (grammar).
Build: 20 pp, 0 overfull, 0 undefined.
- Paper 3e?: Status + intro now state Lemma 7.4/Cor 7.5 formally verified (CI 50504072092); r8 review noted. 22 pp.
- 19 Dec: release drafts in audit/release-drafts/ (Sonnet, mirrors strong-freeness release). Coordinator spot-check:
  author "Jeffery Kline" matches paper + predecessor CFF; no email/paths. To fix at README review: decision-tree
  bullet must say "for adaptive strategies" (r8 B4) and not imply a single previous bound (BHZ 2^{2t+o(t)} log m).
  Open TBDs listed in drafts' NOTES.md. Lean release items: remove ALLOW_SORRY or state gaps; toolchain v4.37.0-rc2.
- 19 Dec: author approved AGM sentence in Remark 7.3 (Thm 4.12 verified by coordinator from arXiv HTML v1) + bib AGM; Role of AI = standard text verbatim (admit-research-release skill). Status paragraph [Author: confirm] still open.
- 19 Dec: Status section removed (house style); provenance facts moved to Earlier work; new \section*{Formal verification} (Thms 1.9, 7.4/7.5, Prop 5.2 full; 1.3, 1.4 minus last sentence; 1.2 hypothesis). Removed text saved to audit/release-drafts/status-paragraph-removed-2026-12-19.tex for README/VERIFICATION. 21 pp.
- 19 Dec: abstract final paragraph -> 'For a much weaker task than recovery there is also a converse: … if and only if …' (author chose version 1).
- 19 Dec: abstract 'uniformly random Hadamard matrix' -> 'a Hadamard matrix chosen uniformly at random from those of order n' (author).
- 19 Dec: abstract final paragraph tightened 59 -> 52 words (whitespace tokens) ('Prediction, a much weaker task than recovery, is equivalent to counting. …').
- 19 Dec: abstract final paragraph -> '... of a Hadamard matrix of order n, chosen uniformly at random, suffice to predict a random unseen entry ...' (author accepted).

## 19 Dec (late): README draft fixes (audit/release-drafts/README.md, not the paper)
- Intro DT sentence: "deterministic adaptive", factor 2^t below Bshouty's bound "for adaptive strategies".
- Intro final sentence replaced by the adopted abstract wording (prediction ⇔ counting).
- DT bullet: adaptive qualifier; BHZ deterministic and randomized bounds stated as in the paper (§7 comparison).
  Coordinator error caught before writing: first draft said randomized Õ(2^t log m); paper says Õ(4^t)+2^t log m. Fixed.
- README pushed to main as 365656f (author-authorized 19 Dec): draft + pre-release banner line; 13 [[TBD]] items open; scanned for paths/email (none).

## 19 Dec (late): r7 cross-family fixes (commit after 365656f)
- Verified before writing: hosting-record sentence (web fetch, verbatim); Bshouty–Costa Thm 1 O(d2^d log n)
  deterministic nonadaptive for d-juntas (web fetch, HTML text); lower-bound construction for t ≤ m/2 re-derived
  (distinct functions; m−t+1 ≥ √m since m/2+1 ≥ √m); multilinear reduction.
- Applied: C09, P19, A09, A10 (abstract names Bshouty), C03 (quote), C04, F04; README n ≥ e^{C'} and DT bullet.
- Not applied (cosmetic, author's call): A13 "much weaker" in the abstract; layer-0 "in all" wording; base-case
  ordering in the restriction count. Pending: README bibliography link for Bshouty–Costa (at freeze).
- 22 pp, 0 overfull, 0 undefined.

- Round-count sentence added at end of the proof of Thm 1.9 (author-approved, phrased as "may"; "Nothing in this paper depends on this."). No claim; Lean scope unaffected.
- Rounds note reworded per reviewer: "We do not pursue this refinement here, and nothing in this paper depends on it." (we did explore it, so "have not tried" was inaccurate).

## 2026-12-20 Formal verification section (option 1)
- Replaced the section with the option-1 text: Thm 1.2 unconditional in the paper, Lean-verified
  conditional on five lattice facts (listed); unconditional statement recorded as a Prop; review
  sentence from audit/lean/fidelity-final-inputs.md (INPUTS-SOUND, "assuming the classical theorems
  ... and Blackthorn's proved Lean theorems, AllInputs is inhabited by the intended model"), labelled
  AI and not machine-checked. Route list checked against LEDGER (Lemma 5.1 route l.53; log^6 split and
  decreasing-sum recursion l.213; schedule l.217-225; AM-GM l.271), 13-report (AM-GM), l4plus-A
  (ldet_coord via height inequality). Lean facts checked at main feb22a4: zero sorry, ALLOW_SORRY absent,
  *_of_local take LocalCountBound C, LocalCountStatement is a def. Build: 22 pp, 0 overfull, 0 undefined.

## 2026-12-20 README verification section
- Status table and Lean section rewritten for option 1 (unconditional on paper, conditional in Lean; five facts listed; AI review sentence; consequences; route changes; v1.1 line). Removed TBDs on theorem and section numbers (checked against build/main.aux). Dropped the unverified clause that Lemma 2.7 is "not covered by Blackthorn's Lean files" (the final fidelity review traces the catalogue input to a general Blackthorn theorem). Replaced the nonexistent `make lean` and VERIFICATION.md references with the lake commands and the CI workflow link. 9 TBDs remain, all author or freeze items.

## 2026-12-20 README intro = paper abstract
- Author: "readme abstract should match paper abstract". Replaced the three intro paragraphs with the
  paper abstract verbatim (diff against the main.tex abstract: identical). The explicit threshold and
  failure-probability sentence left the intro; the Theorem 1.1 bullet in What is new keeps the failure bound.
- Theorem 1.1 bullet made self-contained (it said "the statement above", which pointed at the replaced
  intro and left C' undefined); wording checked against Theorem 1.1 and the sentence after it (main.tex l.67-70).

## 2026-12-20 README: comparison table, formal-verification blurb, Earlier-work fix (author-forwarded review)
- What is new: bullets replaced by a question / earlier results / this paper table plus one paragraph
  (sampling hypothesis, decision-tree range, Bshouty-Costa, BHZ, no efficient decoder). Each cell checked:
  Kline 2019 wording from main.tex Earlier work ("one can expect to recover ... deleted"); Blackthorn's
  question from main.tex (log|H_n| >= c n^2/log n infinitely often, [Bl, S6]) -- the review's paraphrase
  "whether the bound can be improved" was replaced by the paper's statement; ETD bound
  O((pl)^2/log(2+pl)) from Remark (main.tex l.594), attributed to the Hegedus-Moshkov bound via Bshouty
  Lemma 3; Bshouty Theorem 8 on PDF page 39 (pdftotext of the frozen copy). "None known to us" in place
  of a bare dash. Theorem numbers added per row.
- Formal-verification blurb after the table: "main results" (not "all new mathematics"; Remark 1.8 is
  outside), conditional on five lattice facts, adaptive + decision trees + Props 1.3, 5.2 in full.
- Earlier work: removed "relies ... on his Lean formalization"; our Lean does not use it. Blackthorn
  disclosure now quotes the paper's wording. Restored "that use is not covered by Blackthorn's Lean files"
  for Lemma 2.7 (the paper says it; my earlier removal made README and paper disagree -- correction).

## 2026-12-20 Abstract: formal-verification sentences (author suggestion)
- Added as a final abstract paragraph (paper and README, identical): "The adaptive identification theorem
  and its decision-tree application are formally verified in Lean 4. The local counting theorem and its
  consequences are formally verified conditional on five explicitly stated lattice facts from the literature."
  Changes from the suggestion: "inputs" -> "facts" (the paper's Formal verification section and README
  say "facts"); "explicit" -> "explicitly stated"; "from the literature" added so the hypotheses do not
  read as open conjectures. Scope checked: Thm 1.9, Lemma 7.4, Cor 7.5 full; Thm 1.1, Cors 1.5-1.7, 1.10
  conditional. 22 pp, 0 overfull, 0 undefined.

## 2026-12-20 What is new: line-by-line check against the paper (author request)
Checked each cell against main.tex: Thm 1.2 (l.80), Thm 1.1 (l.67), Prop 1.3 (l.89), Cor 1.10 (l.176),
Cors 1.5/1.6 (l.131-143), Thm 1.9 (l.166), ETD remark (l.594), Bshouty Thm 8 (l.625), BHZ/BC sentences,
Kline 2019 and Blackthorn's question (Earlier work, l.61), prior-art scan 2026-12-19 item 3 (consequences:
NONE FOUND, supports "None known to us" for Prop 1.3). Fixes:
- Adaptive row: "None known to us" was wrong -- querying all n^2 entries trivially works, and the
  Hegedus-Moshkov bound gives O(n^4/log^3 n) (paper l.594). Now stated.
- Prediction row: added the model (uniformly random entries of a uniformly random Hadamard matrix,
  best predictor), as in Cor 1.6 and the sentence after it.
- Recovery row: "uniformly random".
- Codeword row: the ETD estimate needs p <= 1/2 (paper l.594).
- Paragraph: restored when each decision-tree bound is smaller (paper's BHZ comparison), and that we do
  not consider the running time of the adaptive strategies (BHZ's are polynomial-time; paper says
  "we do not consider the running time of the strategy").

## 2026-12-20 Abstract: paragraphs 2 and 3 swapped (author)
- The local counting theorem and proof method now follow the recovery paragraph; adaptive identification and decision trees come third. Paper and README identical; 22 pp clean.

## 2026-12-20 What is new APPROVED by author
- Removed the approval TBD. Re-check at freeze only if the prior-art rescan changes a row.

## 2026-12-20 Abstract FROZEN (author)
- Final changes: prediction paragraph moved to third place and replaced by the author's wording
  ("Predicting a single unseen entry characterizes when Blackthorn's bound can be improved. ...");
  checked against Cor 1.6 (any infinite set of orders; uniform matrix; uniformly random cells; best
  predictor; random unrevealed cell). "Bshouty's deterministic bound". Paper and README identical.
  2200 characters (arXiv limit 1920: prepare an abridged submission abstract separately if ever needed).
- Author: "freeze it". No further abstract edits except a correction of fact.

## 2026-12-20 README What is new: three nudges from an outside reading (author-forwarded, optional)
- Fixed-set row reworded as "How large must a fixed set of cells be...": earlier = trivially all n^2
  cells; this paper = more than n^2/4 (Prop 1.3). Dropped the reviewer-suggested "no lower bound known"
  idea: a counting lower bound log2|H_n| is trivial, so that phrase would be false.
- Prediction row: "at which Hadamard matrices exist" (Cor 1.6 hypothesis).
- Decision-tree row: "a function computed by a decision tree of depth at most t" (paper's DT_t(m),
  defined as depth at most t; the theorem identifies functions, not trees). Abstract unchanged (frozen;
  "every function computed by a decision tree of depth t" is implied by the at-most-t statement).

## 2026-12-20 Release prep (part B)
- P1 rescan (Sonnet, audit/prior-art-rescan/report.md): NO-NEW-PRIOR-ART; 2 optional RELATED (Hexagon
  2612.02279, 2612.04080; neither counts Hadamard matrices nor identifies codewords adaptively). Coordinator
  checks: benblackthorn/formalizations commits since 19 Dec touch other directories (gh api, 7 commits);
  gh search code (5 generic queries) returned nothing, with a passing control ("Hadamard" returns hits).
- Branches: every remote and local branch tip verified ancestor of origin/main; all branches merged;
  no stash. Deleted remote l4, l4-plus, l4-plus-b, lean-adaptive, lean-dt, lean-l0b, lean-sparse
  Kept lean (v1.1 development).

## 2026-12-20 Late-statement check (cold Opus, audit/late-statements/report.md, inputs a718338): FIXES-NEEDED 3 must-fix, 14 cosmetic, 92/92
Validated and applied:
- MF1 (A17/W24) OVERCLAIM "its consequences": Remark 1.8 and the last sentence of Prop 1.4 are not
  formalized (Statements.lean says so). Abstract (paper and README; correction of fact, freeze
  exception) -> "its main consequences"; README summary lists Thm 1.1, Cors 1.5-1.7, 1.10.
- MF2 (F14/P9) OVERCLAIM "follow from results that Blackthorn proves in Lean": -> "reports proving";
  "we have not replayed that formalization or connected it to ours"; added that our formalization
  derives the bound of Lemma 2.7 for arbitrary rational subspaces from facts 3 and 5 (verified:
  Assemble.lean l.81 cheap_classes := D2.cheap_classes b.D b.dual_vol b.catalogue), which removes the
  apparent conflict with Earlier work ("not covered by [BlLean]").
- MF3 (W10): already fixed in 8188725 (after the frozen inputs).
- Cosmetic applied: F9 "Gram determinant" (Lean H is the Gram determinant = squared covolume); F15/P10
  "true heights" -> "Gram determinants"; P8 item 3 "dual of that lattice"; W7 row 4 earlier result is
  only the trivial bound (the O(n^4/log^3 n) figure uses Thm 1.2); E4 Blackthorn's exceptions
  (Remarks 2.5, 3.2, 4.5). Not applied: F10 (README numbers the five facts), F13/F18e/P2/E6
  (unverifiable offline; schedule exam l4-schedule/report.md covers F18e), W2, W5 (row reworded
  earlier), W28, P5. 22 pp, 0 overfull, 0 undefined; abstracts identical.

## 2026-12-20 Audit record published
- audit/ now holds the published record (see audit/README.md): review ledgers and reports, prior-art
  searches, Lean ledger and fidelity reviews, with local paths, private-notes references and process
  remarks removed. Withheld: frozen manuscript copies and third-party texts (digests only), plans,
  prompts, an excerpt of the private notes used as a review input (digest only), and a stopped,
  partial audit of a possible refinement of the round count that the paper does not use.

## 2026-12-20 r7 scope corrected (outside reading)
- ADMISSION.md and audit/README.md had called r7 a blind examination of the whole paper; its Stage 1 packet (statement.md) assumes Theorem 1.2 and targets adaptive identification, decision trees, comparisons and disclosures. Corrected; r2 described as covering the core mathematics (its ledger lists Lemmas 3.2, 3.3, Prop 3.1, lattice extensions, Thm 4.1, Thm 1.2).

## 2026-12-20 Release-candidate marks
- Paper: running head "Version 1.0.0" (was "Draft, not for release"); title-page date "December 19, 2026", "Version 1.0.0" (DOI added to the living copy after archiving). README: release-candidate status line as in the previous release; draft banner and all TBDs removed; citation without DOI until archiving. 22 pp, 0 overfull, 0 undefined.

## 2026-12-19 (Chicago) P1 accepted; uncached run; manifest
- Author accepted P1 as PARTIAL. Uncached Lean run 50567591990 on main 96b956a: success, ~6 min build; axiom report identical to evidence/lean-axioms.txt line for line; recorded in VERIFICATION.md. MANIFEST.sha256 generated over all tracked files (git ls-files) except itself.

## 2026-12-19 (Chicago) Admitted v1.0.0
- Repo made public (author). Tag v1.0.0 -> 572cb74; GitHub release published 02:11 UTC 20 Dec. Zenodo record 25435808 (version DOI 10.5281/zenodo.25435808; concept 10.5281/zenodo.25435807); DataCite metadata checked; Zenodo API (via fetch agent) reports file jeff-kline/hadamard-random-entry-recovery-v1.0.0.zip, 1188814 bytes, md5 349fb8d5c7f95d99bdcb474670b153b9 = GitHub zipball (downloaded twice, identical). Direct Zenodo download blocked (403, network flagged). Zipball: manifest 236/236 OK, PDF rebuild byte-identical. README status, CITATION (date-released, DOIs), CORRECTIONS versions, paper title-page DOI (living copy), ADMISSION ADMITTED, manifest regenerated.

## 2026-12-19 (Chicago) Site entry
- Site entry live (jeff-kline.github.io 344bf45; blurb in the author's wording, decision-tree sentence scoped to Bshouty's deterministic query bound; links to Blackthorn's preprint and Bshouty Thm 8).

## 2026-12-20 (Chicago) Version 1.1 formalization
- Lean proves the five lattice facts (facts 1-3 directly; facts 4-5 from an included, adapted copy of part of Blackthorn's Lean supplement, 363 Lean files, 19 adapted). `LocalCount.local_count` proves Theorem 1.2; `Unconditional.lean` proves Theorem 1.1 (three models) and Corollaries 1.5, 1.6, 1.7, 1.10. Ledger: lean/rounds/v1.1-integration.md. Uncached run 50592991836 (a30b152) and main run 50600278568 (66bbb5b) green; axiom report equals evidence/lean-axioms-v1.1.txt.
- Reviews: Track A statement fidelity (FAITHFUL-WITH-NOTES); integration audit at 899ce81 (SOUND-WITH-NOTES; documentation must-fix items addressed); cold check of the v1.1 sentences (4 must-fix, applied). Published in audit/lean/.

## 2026-12-20 (Chicago) Version 1.1 wording
- Author approved the v1.1 wording of the paper, README and VERIFICATION, and the licence note for lean/vendor/. Abstract's verification sentence revised twice with the author's approval, finally: "The local counting theorem, the adaptive identification theorem and their main consequences are formally verified in Lean 4, incorporating lattice results from Blackthorn's formalization." Paper header: version 1.1.0, 20 December 2026 (DOI line to be restored after archiving).
- README status table split into paper and Lean columns at the author's request; "Not formalized" bullet added (last sentence of Proposition 1.4, Remark 1.8, comments in Remarks 2.8, 4.2, 7.3). Comma splice in Earlier work fixed (external review). "New in version 1.1" note added below the status line (author-approved; "main consequences", "no assumed lattice facts" after the cold check).

## 2026-12-20 (Chicago) Admitted v1.1.0
- Tag v1.1.0 -> 79c7edf; GitHub release published 13:11 UTC. Zenodo record 25452098 (version DOI 10.5281/zenodo.25452098; concept 10.5281/zenodo.25435807); its file downloaded from Zenodo is byte-identical to the GitHub zipball (2698078 bytes, MD5 31910bea31d700fd288b78eb54317156); manifest verifies and the PDF rebuilds byte for byte from it. CI run 50603066710 at the tag green. DOI added to the living copy (paper header, README, CITATION.cff, CORRECTIONS.md).

## 2026-12-20 (Chicago) Site entry for v1.1.0
- jeff-kline.github.io b80a887: DOI switched to 10.5281/zenodo.25452098; Rev. 20 Dec marker linking CORRECTIONS.md; last two blurb sentences replaced by "Each of these results is formally verified in Lean 4." (author-approved; every result named in the blurb is formalized).
