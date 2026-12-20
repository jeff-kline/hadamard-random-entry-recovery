# r4: §69 adaptive identification (ledger)

Inputs: inputs.sha256 (private-notes/1.md full afa3eb52…, proof.md 2d939c2e…). Packet: packet-statement.md.

## Prior art (Sonnet, 2 passes) -> ../prior-art/scan-adaptive-2026-12-18.md
Verdict after pass 2: CLEAR relative to the sources read. Not anticipated. Claim novelty relative to Moshkov/Hegedűs,
not as an absolute.
Coordinator validation:
- Bshouty survey arXiv:1706.03935, Lemma 3 (text checked, pdftotext): OPT_AD(C) ≤ 2·(ETD/log ETD)·log|C| + ETD
  (Moshkov [158,208]); Moshkov gives classes where this is tight. CONFIRMED as quoted.
- ETD(C) ≤ 8λM under (267): re-derived. For any h, nearest codeword x*, d(h,y) ≥ d(x*,y)/2; Bernoulli(2λ) set:
  E#rivals ≤ Σ e^{-λ d(x*,y)} ≤ 1/2; P(|S| > 8λM) ≤ 1/4. CONFIRMED (case 2λ ≥ 1 trivial).
- Hence the known bound gives O((λM)²/log(λM)) under (267) (log|C| ≤ λM + O(1)); Hadamard: ~n⁴/log³n, worse
  than n². The candidate's O(λM) is not implied by Moshkov/Hegedűs.
- Note for the exam: Moshkov's tight classes, if the candidate is true, must violate (267) with small λM.
  They are a natural test family; not yet checked.
Unread: Hegedűs 1995, Hellerstein et al. 1996 and Moshkov 1983 originals; Dasgupta 2005 full text; post-2018
literature beyond the survey; fast-follow covered only by shallow gh searches.

## Cold exam (Opus, two stages)
- Stage 1 initial.md: NOT-BROKEN. sha256 b7d4cc90…304ca (matches line 1 of proof-audit.md; recomputed by coordinator).
  ~430 small codes + structured families; max exact depth/(Mλ*) = 0.866. (267) ⇒ log|C| ≤ Mλ + log 2 and
  ETD ≤ 2λM + O(1) (examiner; consistent with coordinator's 8λM). Examiner did not derive Claim B independently.
- Stage 2 proof-audit.md: VERIFIED for Claims A–D (C conditional on Thm 1.2 and Lemma 5.1; threshold n ≥ 34);
  15/15 load-bearing steps; 0 must-fix. Errata W1–W5 cosmetic (W1: loop (265) must say one triggering y per
  iteration, freshness rechecked; W5: two closing remarks of §69.5 rest on (241), Cor 1.5, not in extract).
- Coordinator spot-check (re-derived, not read off the audit): (264) hypergeometric factor ≤ 1, walk-weight sum
  h^s(2h)^{-s}, union = Σ|U_t| by disjointness; (266) witness walk hypotheses, trip length < 2·fresh/ε_j, algebra
  W ≤ ε_jD_j/2; final batch e^{-3λD_i} vs e^{2λD_i} pairs; §69.5 stars-and-bars 2^{s+h-j-1}, sum-of-squares ≤ 1/4,
  λD_j ≥ 2^{h-j-1}log 2. All CONFIRMED.
- Status: one cold examiner (same model family) + coordinator. Not yet examined by a second model family.
  Not in the paper. Not folded into the paper at this stage.

## Prior-art follow-up, 19 Dec (Sonnet; audit/prior-art/scan-adaptive-followup-2026-12-19.md)
Verdict CLEAR (not proof of absence). Closest: Moshkov/Hegedűs bound as Lemma 8 of Bshouty–Makhoul
(arXiv 1802.00233; tight by Moshkov's example, so OPT = O(ETD + log|C|) fails for general classes); randomized
fractional-ETD bound R = O((fETD/log(1+fETD)) log|C|), Arunachalam–Gilani–Mande arXiv 2609.38073 Thm 4.12.
Both keep the log|C| factor. Coordinator note: the agent's side inference "fETD ≤ pℓ/ln 2" should read λ/ln 2
(d ≥ ln 2/λ, λ = −log(1−p) ≥ p) for codeword targets; immaterial (not in the paper). Consistency check: under (2),
Moshkov-type tight examples must violate the hypothesis (else OPT ≤ Kpℓ would contradict OPT = Ω((E/log E) log n)
with E ≤ 8pℓ, log n ≤ 2pℓ) — a sanity probe for the cross-family exam, not a finding.
Not read in full: Hegedűs 1995 original, Moshkov originals, BCG 2002, Servedio–Gortler 2004; group-testing,
identifying-code and splitting-index papers (snippets only).
Open: whether to cite 2609.38073 in Earlier work (coordinator must read Thm 4.12 first).
