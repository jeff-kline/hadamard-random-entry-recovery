# L4 package E report

## Statements (new files: LocalCount/L4/Main.lean strict, LocalCount/L4/Final.lean non-strict)
- `LocalCount.L4.sparse_bound_exists : ∃ S : ℝ, 1 ≤ S ∧ SparseBound S` (from `LocalCount.sparse_range`, S = max 1 C; imports `LocalCount.Sparse.Theorem`, not Statements).
- `LocalCount.L4.local_count_of_lattice (L : Level.LatticeFacts) (hOL : OneLevelStatement L) : ∃ C : ℝ, LocalCountBound C` = rows_of_lattice, dense_of_rows, combine.
- `LocalCount.L4.local_count_via_one_level (L : Level.LatticeFacts) : ∃ C : ℝ, LocalCountBound C` = local_count_of_lattice L (oneLevel_holds L).

## Runs
- 50531402237: merge 565a7b1, success.
- 50533618224: commit with Main/Final, success (first try; 1 of 10 runs used, 0 failures).
- Axioms (from CI log): sparse_bound_exists and local_count_of_lattice: [propext, Classical.choice, Quot.sound]. local_count_via_one_level: also sorryAx (expected: the Level.Statements placeholder for Proposition 3.1).

## Closure of LocalCount.L4.Main (scripts/closure.sh), no Statements/Level.Statements/OneLevelAdapter/L4.Final module
LocalCount.L4.Main LocalCount.L4.Rows LocalCount.L4.Dense LocalCount.L4.Combine LocalCount.Sparse.Theorem LocalCount.L4.RowsCore LocalCount.L4.OLMono LocalCount.L4.OneLevelHyp LocalCount.L4.Contracts LocalCount.L4.Asympt LocalCount.L4.Rec LocalCount.Defs LocalCount.Sparse.Final LocalCount.L4.HighPhase LocalCount.L4.RowsSmall LocalCount.L4.Chain LocalCount.Level.Defs LocalCount.L4.Strip LocalCount.L4.RecArith LocalCount.Sparse.Main LocalCount.L4.HighStage LocalCount.L4.LowPhase LocalCount.L4.Stage LocalCount.L4.SchedSeq LocalCount.L4.DenseL1 LocalCount.L4.Perm LocalCount.L1.Distance LocalCount.Sparse.Chernoff LocalCount.Sparse.Guess LocalCount.Sparse.Binom LocalCount.Sparse.Pass LocalCount.Sparse.Arith LocalCount.Sparse.Code LocalCount.L4.LevelsCore LocalCount.L4.Open LocalCount.L4.DenseOpen LocalCount.L4.LowStage LocalCount.L4.State LocalCount.L4.Sched LocalCount.Level.EntropyBounds LocalCount.L4.Fibre LocalCount.Level.Proofs.Anchors LocalCount.L4.Retain LocalCount.Level.Entropy LocalCount.Level.Proofs.Rank 
(Sparse.Final is the Sparse module, not L4.Final.) .github not edited; the strict CI step to add: `sh scripts/closure.sh LocalCount.L4.Main | grep -E 'Statements|OneLevelAdapter|L4\.Final' && exit 1`.

## How pinned local_count obtains LatticeFacts
It does not. `theorem local_count : ∃ C : ℝ, LocalCountBound C := by sorry` (Statements.lean line 146) has no LatticeFacts argument, no section variable, no hypothesis. A proof needs a LatticeFacts instance (Blackthorn's Section 2 package), which the repo does not construct. So Final cannot close local_count as pinned; it proves the version universally quantified over L.

## Proposed Statements.lean delegation (NOT made)
Not a one-liner under the current signature. Options: (a) change to `theorem local_count (L : Level.LatticeFacts) : ∃ C : ℝ, LocalCountBound C := L4.local_count_via_one_level L` plus `import LocalCount.L4.Final` (changes the pinned signature; downstream users of local_count would need an L); or (b) keep as is and state conditional version separately. Import cycle check: Statements.lean imports only L1.* and Defs; Final imports L4.Main, OneLevelAdapter (-> Level.Statements, OneLevelHyp). Level.Statements imports Level.* only (no LocalCount.Statements), and no L4 file imports LocalCount.Statements, so no cycle. Not compiled; checked by import inspection only.

## Deviations
None from the targets. Strict CI step not added (cannot edit .github).
