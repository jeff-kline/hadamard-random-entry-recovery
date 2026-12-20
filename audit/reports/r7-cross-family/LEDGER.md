# Cross-family exam r7 (adaptive identification + abstract): ledger

Prepared 19 Dec 2026 by the coordinator; author runs it in Codex (gpt-6.3-astra; effort high, xhigh for Stage 2).
Inputs: frozen/ = manuscript at 46aebd8 (main.tex 7b74999d…), Bshouty survey; statement.md (Stage 1 packet).
Hashes: inputs.sha256. Prompt: HANDOFF.md. Report goes to reports/codex-exam.md.
Status: NOT RUN.

## Refreeze, 19 Dec 2026 (author forwarded a pre-run review)
- Review: exam design sound; three changes: refresh frozen manuscript (7 commits since 46aebd8), preserve blindness
  (handoff revealed proof strategy before Stage 1), emphasize prior art. Effort high, escalate if needed.
- Coordinator correction: my earlier note said post-freeze changes were Status/abstract/Role of AI only; in fact
  Remark 7.3 (AGM sentence) and the Earlier-work disclosure also changed. Refreeze was needed.
- Done: frozen/ = 9c336ac (main.tex, main.pdf built clean 21 pp, 0 overfull, 0 undefined) + Bshouty, BHZ, AGM PDFs;
  statement.md abstract sentences updated verbatim; STAGE1.md (statement + prior art, blind) and STAGE2.md (proof
  checklist, comparisons, abstract, Formal verification scope) split; old packet moved to frozen-46aebd8/.
- Suspicion handed over: abstract "improving the previous deterministic bound O(t4^t log m)" (singular) vs BHZ
  deterministic 2^{5.83t}+2^{2t+o(t)} log m.
Status: READY, NOT RUN.

## Result (author-run, 19 Dec): SURVIVES-WITH-FIXES — Stage 1 NOT-BROKEN, Stage 2 VERIFIED, 52/52 checked
- Private working record (not published).
- Prior art PARTIAL-OVERLAP: Bshouty–Costa 1706.06934 Thm 1 (t-juntas), Bshouty Lemma 3 (general). Now cited.
- Must-fix C09, P19, A09 applied; A10, C03, C04, F04 applied; A13 and two proof-wording items left (cosmetic).
- Strengthening (rounds h, K = 60) proposed by the examiner; NOT adopted pending an independent audit.
- AUTHOR DECISION 19 Dec: math frozen for this release, to stay consistent with Lean and the completed audits. The
  stronger round bound (h rounds, K = 60) is NOT adopted; its cold audit (r9-rounds) was stopped. Recorded as future
  work; the argument is in a private working record (not published).
  From here, paper edits are limited to wording, disclosures, citations and Lean-scope updates.
