# r8 audit (decision-tree application, 9aaefd3): ledger
Auditor Opus, cold. FIXES-NEEDED: 2 must-fix, 8 cosmetic, 34/34. Lemma 7.4 and Cor 7.5: no mathematical error
(re-derived first; enumeration m ≤ 5: Δ = 2^{m−t} when t ≤ m; counting bound over all F for 8 (m,t); max sum at
paper's p ≤ 2e-4).
Coordinator validation/edits:
- B4 CONFIRMED: intro now "For adaptive strategies … gap of O(t)".
- B7 CONFIRMED: Õ hides poly(t) (standard: polylog(4^t)); comparison now in terms of "2^t times that factor";
  auditor reports BHZ Cor 10 = O(t^5 4^t + 2^t log m) (not read by coordinator; text does not depend on it).
- A12 K ≥ 1 stated; B2 "Problem 6.1"; B11 4^t unified; C6 stray \label removed.
- Not applied: A16/C5 notation reuse (local, harmless); B8 (abstract singular "previous bound" judged fair by
  auditor); C3 (m ≥ 2 implicit in O(·log m)).
