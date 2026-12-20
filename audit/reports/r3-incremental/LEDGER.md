# r3 incremental audit: ledger (19 Dec 2026)

Auditor: cold Opus. Scope: Corollary 1.7 and its proof; the 22 r2 corrections; the gap half-sentence.
Report: report.md. Inputs were frozen with hashes (inputs.sha256).
Verdict: FIXES-NEEDED. 47 claims checked; 1 wrong, 6 imprecise, 1 unverifiable, 39 confirmed; 3 must-fix.
- Corollary 1.7 mathematics confirmed, including brute force at orders 2 and 4.
- All r2 hunks confirmed; the Lean sentence matches Blackthorn verbatim.

## Coordinator validation and edits
- **C17-k (WRONG), confirmed.** The lead-in called p_n ≤ |H_n|2^{-m} "the pigeonhole bound". In the paper,
  "pigeonhole" means Prop 1.4, which at b = m is off by the factor 1/p_n. Origin: the coordinator adopted
  the relayed suggestion's framing without checking the term against §1.2 (a coordinator-introduced
  defect). Rewritten: "Each Hadamard matrix realizes one sign pattern, so the probability is at most
  |H_n|2^{-m}; at the scale of Theorem 1.1 this trivial bound is sharp."
- **C17-l, confirmed.** "almost surely" replaced by "with probability tending to one".
- **D-4, confirmed.** The Status paragraph is updated: second model family, the corrections, and this review.
  The [Author: confirm] marker is kept.
- **Cosmetics applied:**
  - "centre" → "center"; G_M, U_M → 𝒢_M, 𝒰_M (clashes with the Gram matrix G and with U_R);
  - the "no computational shortcut" justification;
  - GAP-3, rephrased to "the best bounds we know of … differ by a factor of order n/log³ n";
  - "a few pivot coordinates" → "pivot coordinates".
- **Not applied (cosmetic):**
  - the corollary's m clashes with the row length m in §§2–4;
  - the per-order vs asymptotic wording of the abstract's optimality sentence (R2-h01).
Build: 16 pp, clean. The fix text itself has not been re-audited; it is small and the coordinator checked it.
