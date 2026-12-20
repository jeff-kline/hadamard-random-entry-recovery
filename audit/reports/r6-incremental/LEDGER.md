# r6 incremental audit (changes 327f4f4..ee126c6): ledger

Auditor: Opus, cold. Report: report.md. Inputs: frozen/ (main.tex 743644ff…), inputs.sha256.
Verdict FIXES-NEEDED: 1 must-fix, 7 cosmetic, 34/34 checked. Six corrections re-derived and confirmed; abstract no overclaim.

Coordinator validation and edits:
- C7 (must-fix) CONFIRMED: Prop 1.4(ii) ends "On 𝒩, Theorem 1.1 is optimal up to the value of the constant",
  which uses Thm 1.1 (conditional in Lean). Status now: Prop 1.3 in full; Prop 1.4 apart from its last sentence.
- A4: abstract "At every order n ≥ 2 admitting …" (N undefined at n = 1). Applied.
- A9: abstract final sentence now "o(N) … entries … suffice to predict" (existential reading, as in the intro). Applied.
- C3: "any positive integer lower bound". Applied.
- D3: Bshouty p. 20 states the example as Ω(·) and "best possible": now "best possible up to a constant factor". Applied.
- D4/B5: ETD ≥ 2 parenthetical moved to a separate sentence of ours; ETD = 1 iff |X| = 2 (coordinator proof:
  coordinatewise majority vector when |X| ≥ 3), then one query. Earlier work: "for codes with at least three codewords".
- C15 (no repository/commit for the Lean code): DEFERRED to release (repo private; add the archived DOI/commit then).
- Auditor's brief correction accepted: Lemma 3 is on p. 19, examples on p. 20; paper cites p. 20 only for the examples (correct).
Build: 20 pp, 0 overfull, 0 undefined. Abstract 247 words.
