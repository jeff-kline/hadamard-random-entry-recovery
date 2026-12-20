# Cross-family exam (r2) — ledger, 18–19 December 2026

Examiner: Codex gpt-6.3-astra (author ran it; the report says "single HIGH thread per override", so effort was high,
not the xhigh in the handoff). Report: reports/codex-exam.md; small-case script: reports/scripts/small.py.
Inputs: frozen/ (main.tex dc62bc35…). The coordinator re-checked the hashes from frozen/ afterwards: 4/4 OK.

Verdict: SURVIVES-WITH-FIXES. 70 claims, 70 checked: 56 confirmed, 0 wrong, 0 gap, 2 overclaim, 10 imprecise,
2 unverifiable, 7 must-fix. Lemma 3.2, Lemma 3.3, Proposition 3.1, the lattice extensions, Theorem 4.1, Theorem 1.2,
Theorem 1.1 and Corollary 1.6 are all confirmed.

Disclosure: the examiner says it saw parts of §5 and the introduction early. The core arguments got the
reconstruction-first treatment. External priority and publication status were not checked.

## Coordinator validation and edits (paper/main.tex, 22 replacements)

- **Overclaims, both in §1.3 Method:**
  - H_k was defined without the cap ‖y‖² ≤ ku;
  - "each anchor costs O(u)" holds only in aggregate.

  Both confirmed against the text and fixed with the examiner's wording, lightly adapted.
- **Domains:**
  - Cor 1.5 at n = 1 divides by log 1; confirmed, n ≥ 2 added;
  - Prop 1.4(i) now ranges over orders with H_n nonempty;
  - the abstract's prediction sentence now ranges over orders where Hadamard matrices exist.
- **Pigeonhole scope:** the abstract optimality sentence now covers uniform targets, probability bounded away
  from zero, and cells independent of the target. The intro now says "at most 2^b patterns given cells
  independent of the target". The sentence after the table separates the fixed-target, positive-fraction and
  all-targets rows.
- **Direct prediction:** the vague "extra factor log(e/e_b)" is replaced by the examiner's Jensen bound
  n²z log(e/z)/log n + n^{39/20}. The coordinator re-derived it: d log(en²/d) is concave.
- **Method lattice wording:** "rational subspaces"; the two-part cheapness description; the quotient rate is now
  O((u/R²) log(3mR²/u)) per Lemma 2.4. Confirmed against Lemma 2.4.
- **Decoding description:** the decoder uses the types and side messages, and the reduced subfamily passes with
  high probability. Fixed.
- **Local conventions:**
  - k = rank Γ and Δ = det Γ in the transference remark;
  - "Let m ≥ 2" before anchor selection;
  - "For t' ≥ 1" before the R₀ range;
  - ties broken toward 0 in Prop 5.2.
- **Lean scope sentence:** "every numbered result of Sections 2–5 except Remarks 2.5, 3.2 and 4.5". Verified by the
  coordinator in Blackthorn's text, line 2050.
- **Open-status sentences** recast as "Blackthorn asks whether …" and "our bounds leave the true recovery threshold
  undetermined".
- Kept: the Kline 2019 deletion comparison. Its abstract wording was checked in r1 (axis D, via the DOI).

Build: 15 pp, no overfull boxes, no undefined references. The revised text has NOT been re-examined.

## Gates
- [x] Cross-family exam: no wrong, no gap.
- [ ] Author: Status and Role of AI text. Status should now say a second model family examined the manuscript.
- [ ] Human expert read before public visibility.
- [ ] Priority search refresh before release.
Convergence: r1 (Anthropic) and r2 (OpenAI) both found no mathematical error in the core. The criterion of two
consecutive clean independent rounds, one from a different model family, is met for mathematics. Both rounds
had must-fix wording items.
