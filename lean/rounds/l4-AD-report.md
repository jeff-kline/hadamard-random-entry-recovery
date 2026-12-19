# L4 packages A and D report

Branch `l4`, based on 3832ec8. Green CI run 50517534478 at commit 63075ea (3 runs used of 14:
50512496522 failed in Strip, 50516471646 failed in Dense, 50517534478 green).

## Modules (all imported from lean/LocalCount.lean; "Built" lines in run 50517534478)
Contracts, Fibre, Combine, Perm, Strip, RecArith, Rec, Dense (all under LocalCount.L4).
Closures of Combine and Dense contain no placeholder (scripts/closure.sh); new files contain no
sorry/admit/native_decide/axiom/unsafe/implemented_by. `Contracts` imports only Defs and Level.Defs.

## Axioms (LocalCountAudit.lean, run 50517534478), all [propext, Classical.choice, Quot.sound]
fibre_log, combine, strip_step, rec_bound, dense_of_rows.

## Statements
- `theorem combine {B S : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S) (hd : DenseBound B) (hs : SparseBound S) : ∃ C : ℝ, 0 < C ∧ LocalCountBound C`
- `theorem dense_of_rows {B : ℝ} (hB : RowsBound B) (hB1 : 1 ≤ B) : DenseBound B`
  (argument order: RowsBound first, then 1 ≤ B)
- `lemma fibre_log (F) (hF : F.Nonempty) (f) : ∃ G ⊆ F, G.Nonempty ∧ (∀ x ∈ G, ∀ y ∈ G, f x = f y) ∧ logc F ≤ logc (F.image f) + logc G`, `logc F = log (max 1 |F|)`; also `exists_fibre` (|F| ≤ |f F| |G|).
- `theorem rec_bound`: for 4 ≤ n, H, antitone a b : ℕ → ℕ, every m ≤ n and every nonempty family G of Hadamard
  matrices agreeing outside the leading m×m square with row/column distances ≤ a, b:
  logc G ≤ 24 B (Fa a m + Fa b m)/log n + 6 B m^(39/20) + n log 2.
- `strip_log`, `strip_step`: rectangular strip lemma (any `ev : α → SignMatrix n`, so transposes need no
  casts), zero-cap case handled inside (min u w = 0 gives at most one strip).

## Contracts
RowsBound, SparseBound, DenseBound are exactly as in the handoff; they elaborated unchanged.
SparseBound typechecks as the body of `sparse_range` only by inspection (not typechecked against
Sparse.sparse_range here: that file lives on lean-sparse). Adapter still to do at integration.
Check of RowsBound against Theorem 4.1: exponent 39/20, term m u / log m, u <= m all match.
Difference: the paper allows 0 <= u; RowsBound inherits u >= 1 from RowProblem, and the u = 0 case is
handled in `strip_log` (not by a theorem about arbitrary families). The paper's theorem is stated for the
full realization set; RowsBound quantifies over any finite subfamily (monotone, as planned).

## Deviations from the plan
- Combine uses the log^6 split exactly as planned; threshold N = N1 + 4 where N1 comes from an
  elementary bound (log n)^7 <= n^(1/20) for n >= (280^7)^40 (log y <= y - 1, no asymptotics library).
- D1 does not charge a permutation: the sorting permutations are fixed for the retained profile class
  (as planned). Permutation by `Tuple.sort` on negated integers.
- Strips use an abstract `ev` map instead of transposing families; recursion uses agreement among
  members of the family instead of a fixed reference matrix.
- Recursion base case m*m <= n uses the injection into Fin m x Fin m -> Bool (cost <= n log 2).

## Remaining work
- Adapter: instantiate `combine` with `Sparse.sparse_range` once lean-sparse is merged
  (SparseBound S from `sparse_range`: take C and max with 1), and with Package B/C's `RowsBound`.
- `dense_of_rows` needs RowsBound B with 1 <= B; `rows_of_lattice` (packages B, C) is not done here.
- Final wrapper local_count_of_lattice (package E).
