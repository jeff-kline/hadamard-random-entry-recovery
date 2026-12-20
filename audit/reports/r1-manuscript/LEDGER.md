# Manuscript audit r1 — ledger (18 December 2026)

Target: frozen/main.tex (sha256 adf6be18…, 13 pp). Inputs and hashes: frozen/inputs.sha256. Rules: RULES.md.
Reports: reports/A-sections-2-3.md, B-sections-4-5.md, C-statements-consequences.md, D-citations.md.

## Verdicts
| Axis | Scope | Model | Claims (checked) | Confirmed | Imprecise | Gap | Unverif. | Must-fix | Verdict |
|---|---|---|---|---|---|---|---|---|---|
| A | §§2–3 lattice facts, Prop 3.1, Lemmas 3.2–3.3 | frontier | 47 (46) | 39 | 7 | 0 | 0 | 0 | SURVIVES |
| B | §§4–5 Thm 4.1, Rem 4.2, Lem 5.1, Prop 5.2, Thm 1.1 | frontier | 52 (52) | 43 | 8 | 1 | 0 | 1 | SURVIVES-WITH-FIXES |
| C | abstract, §1, §6, Status, Role of AI | frontier | 49 (49) | 33 | 15 | 0 | 1 | 2 | SURVIVES-WITH-FIXES |
| D | bibliography, item citations | sonnet | 36 (34) | 28 | 5 | 0 | 2 | 1 | SURVIVES-WITH-FIXES |

No WRONG and no OVERCLAIM in any axis. All four model-family-identical (Anthropic).

## Must-fix findings and coordinator validation
1. **B Prop 5.2 rounding (GAP).** "Round to nearest of {0,±1}" can output the impossible +h_ic; an error position then
   does not fix the entry. Coordinator: CONFIRMED against text; the source note private-notes/3.md line 20 handles it
   ("mapping any invalid value to a fixed sign") — a transcription regression. Fix: round to the nearer of 0, −h_ic;
   an error still needs deviation ≥ 1/2 (the two values are 1 apart), so the Bernstein bound is unchanged. APPLIED.
2. **C Role of AI** contradicted Status ("AI reviews checked the proofs" vs notes only) and understated AI's role.
   CONFIRMED (lines 439/442 of frozen text). Replacement text APPLIED with an author-confirm marker.
3. **C Status** omitted single-family reviewing, Blackthorn provenance (round-1 ledger line 37: Hexagon record says
   primarily AI-generated, no human check), and the Lemma 2.7 extension not covered by BlLean. APPLIED with marker.
4. **D Stepaniants constant** (1/4) is for base-2 logs; natural-log statement true but weaker. Coordinator re-derived:
   iterating |H_2m| ≥ m!|H_m|² gives ln|H_n| ≥ (1/(4 ln 2)+o(1)) n ln² n. Restated in base 2 citing [Bl §6]. APPLIED.
   (D's report that St proves (2m−1)!! was not verified and was not written into the paper.)

## Cosmetic findings applied (50 replacements in one script, then 2 layout edits)
A1–A9 (Bl §3 generality; Lemma 2.7 lattice-point catalogue; (M5) needs a ≥ 7; (M3) s̄ ≤ m/2; ⌊4w⌋ slots; existence of
J; labels fixed then forgotten; C_2 = max(C_1+C_6, C_A); rational law by density — the coordinator checked that the
coefficients are irrational, so the density argument is the right one). B-E2–E9 (densest-sums link; closing-round
factor 2 — coordinator re-derived log(48(m/u)A_0²4^j) = A_0+2.87+2log A_0+1.39j ≤ 2(A_0+2+2j); opening count via the
lemma's proof; t'<1 branch W_0 = W_S; cross term in (4); binomial bound for k > M; table note). C3–C15 (abstract
quantifiers, "infinitely many … fixed c", "law of"; n ≥ e^{C'}; finite sum in Cor 1.2 proof; table labels; mask
independent of X; Cor 1.4 wording; Remark 1.5 setting; §1.2 direction; "bounds the number of trades"). D-S2/S3/S7/S8
(DOIs for Stu, Tao, OW published version, BlLean v1.1.0 Zenodo DOI, von Neumann — all DOIs checked by the coordinator
via Crossref/doi.org; Kline 2019 wording "one can expect to recover"; [Ho] cited without theorem number because D's
"Theorem 2" was from memory; Blackthorn date reduced to "December 2026" because the day was unverified).
Not applied: B-E7 (rename level parameters a_i → α_i; notation clash, deferred to the next revision), B-E10 (optional
two-sentence expansion of Remark 4.2), D-S5 (FJZ arXiv numbering footnote), Stuhler pointer written as "Blackthorn cites it as
[RSD, Lemma 2.4]" (verified in Bl line 437; RSD itself not read).

## Result
paper/main.tex revised (14 pp, no overfull boxes, no undefined references). The revised text is NOT re-audited.
Changes in the revision touch: Prop 5.2 (repair), Status, Role of AI, abstract, §1 wording, bibliography.

## Not covered
Blackthorn's Prop 2.3 and Step 3 internals were taken as cited (hypotheses checked, not re-proved); LRR theorem;
Lean replay; priority search for "We are not aware…" (C unverifiable row); Hexagon date; RSD Lemma 2.4 content;
Hoeffding theorem number for the conditional bound; OW published theorem numbering.

## Gates (unchanged from notes ledger, updated)
- [x] Manuscript audit r1 (this round): no mathematical error; one repaired gap.
- [ ] Re-audit of the revised passages (Prop 5.2, Status, Role of AI), or fold into the cross-family exam.
- [ ] Cross-family examination (Codex) of Prop 3.1 / Lemma 3.2 and Prop 5.2.
- [ ] Author: title, abstract, Status and Role of AI text.
- [ ] Human expert read before public visibility.
Convergence criterion: two consecutive clean independent rounds, at least one from a different model family.

## Post-r1 additions (not audited)
Prop "All targets at once" and Cor "Counting is prediction" were added after this round (see writing-log.md). They are not covered by any audit yet.
