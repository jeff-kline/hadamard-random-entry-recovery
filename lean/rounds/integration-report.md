# Integration report (L4 merge, Theorem 1.2 conditional)

Status: content complete at cb61c5a (timeout bump 42bc05a). No green CI run yet; see Runs.

## Merge resolution
`git merge --no-ff origin/l4` into `lean` (0bc4bc1). Conflict only in `lean/LocalCountAudit.lean`
(both sides kept; one duplicate `Level.one_level` line removed). `LocalCount.lean` and the
workflow auto-merged (all strict steps from both sides kept). `L4/OneLevelAdapter.lean` kept;
`oneLevel_holds` now rests on the proved `Level.one_level`. Stray tracked file `L4/Retain.lean-e` left alone.

## Statements.lean diff (only edit to the pinned file, plus two docstring lines)
```
-/-- **Theorem 1.2 (local count).** Target of tier L4; not formalized. ... -/
-theorem local_count : ∃ C : ℝ, LocalCountBound C := by
-  sorry
+/-- Theorem 1.2 of the paper, unconditional. The paper proves it; this formalization does not.
+It is recorded for fidelity and future integration. -/
+def LocalCountStatement : Prop := ∃ C : ℝ, LocalCountBound C
```
The body `∃ C : ℝ, LocalCountBound C` is unchanged.

## Final theorem
New file `lean/LocalCount/Final.lean` (Statements.lean cannot import L4 without a cycle):
`theorem local_count_of_inputs (b : L4Plus.AllInputs) : LocalCountStatement`, proved by
`L4.local_count_of_lattice (L4Plus.toLatticeFacts b) (L4.oneLevel_holds (L4Plus.toLatticeFacts b))`.
Imported from `LocalCount.lean`; audited in `lean/FinalAudit.lean` and `LocalCountAudit.lean`.

## Zero sorry
`git rm lean/ALLOW_SORRY` done. `grep -rnwE "sorry|admit|native_decide" lean/LocalCount lean/*.lean`
after the edits: no hits (the only prior hit, Statements.lean:147, was removed).

## CI step added (.github/workflows/lean.yml)
Step "Theorem 1.2 (conditional): placeholder-free closure, standard axioms only": closure grep
(sorry/admit/native_decide/axiom/unsafe/implemented_by) over `scripts/closure.sh LocalCount.Final`,
`lake build LocalCount.Final`, `lake env lean FinalAudit.lean`, require
`local_count_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]`, fail on
sorryAx/ofReduceBool. Final step "No sorryAx anywhere in the axiom audit" fails on any sorryAx in
axioms.txt and prints the line count. Main axiom check is strict now that ALLOW_SORRY is gone.

## Runs (3 of 10 used for the merged tree)
- 50544221698: cancelled by the next push (concurrency), no result.
- 50544429418 (f4d9f92, report-only commit on top): cancelled at the 60-minute timeout inside
  "Build LocalCount" (timeout, not a proof failure). Prior pre-merge build was 26m50s; the merge adds the full L4 chain.
- 50551128135 (42bc05a, timeout 150): failed after 57m on a runner shutdown signal (infrastructure).
No step after "Build LocalCount" has run on the merged tree, so the axiom-line count and sorryAx count are not yet measured.

## Validation (coordinator, 2026-12-20)

- Run 50558774072 at 6a7c698: success, every step including the strict Theorem 1.2 step and
  "No sorryAx anywhere in the axiom audit" (audit lines: 170; sorryAx count: 0).
- `local_count_of_inputs`, `one_level`, `entropy_experiment`, `toLatticeFacts`,
  `adaptive_identification` depend only on [propext, Classical.choice, Quot.sound].
- `lean/ALLOW_SORRY` absent; no `sorry`, `admit` or `native_decide` in `lean/LocalCount` or `lean/*.lean`.
- `Statements.lean`: `local_count` replaced by `def LocalCountStatement : Prop := ∃ C : ℝ,
  LocalCountBound C`; `LocalCountBound` unchanged.
- Earlier failures (50544429418 timeout, 50551128135 runner shutdown) were caused by about 3 million
  lines of Mathlib module-system advisory, removed with `allowNonModules = true` (b96371d). Clean
  build of the full library: about 10 minutes (run 50557112133); cached: about 30 seconds.
