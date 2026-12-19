# Round 4 report (adaptive identification: M1 and M5)

Branch `lean`. Green run: 50450667615 (commit "Adaptive: M1 combinators and M5 Corollary 1.10 from Theorem 1.9"), 5m31s, 1 of 14 runs used.

## Status

| Target | Declaration | Files | Status |
|--------|-------------|-------|--------|
| M5 | `adaptive_hadamard_of_local` (Cor 1.10) | proof inline in `Adaptive.lean`; helpers in `Adaptive/HadamardAux.lean` | proved from `adaptive_identification` (used as a sorry lemma) |
| M1 | `Solves`, `solves_done`, `solves_ask`, `Solves.mono_cost`, `Solves.mono_rounds`, `Solves.mono_set` | `Adaptive/Combinators.lean` | proved, sorry-free |

How `sorryAx` was checked: the CI log has `declaration uses sorry` for `Adaptive.lean` only at line 64 (`adaptive_identification`), not at `adaptive_hadamard_of_local`; `#print axioms` shows `sorryAx` for both, so the dependency of the corollary on `sorryAx` is only through `adaptive_identification`. `Combinators.lean` has no sorry warning.

Changes outside new files: `Adaptive.lean` gained two imports (`LocalCount.Statements`, `LocalCount.Adaptive.HadamardAux`) and the proof body of `adaptive_hadamard_of_local`; `LocalCount.lean` gained `import LocalCount.Adaptive.Combinators`. No statement or definition was changed.

## Structural issue for M2 to M4

`Strategy`, `result`, `cost`, `rounds` and `flat` are defined in `Adaptive.lean`, the same file as the pinned statements. A helper file that mentions `Strategy` must import `LocalCount.Adaptive`, so `Adaptive.lean` cannot import it back to fill the body of `adaptive_identification`. For M5 I avoided this by keeping the strategy-dependent glue inline in the body and putting only strategy-free facts in `HadamardAux.lean`. For M2 to M4 the proof of `adaptive_identification` will need either (a) a split of the definitions into `Adaptive/Defs.lean` (a move, no change of content) with `Adaptive.lean` importing it, or (b) the entire proof inline. I recommend (a); the coordinator should decide before M3.

## Routes

* Constants: `p = (2C+1)/log n` instead of the brief's `(C+1)/log n`, so that the existing `exp_sum_bound` (needs `q ≥ 2C/log n`, gives `n² e^{-qn/2}`) is reused; the large case is `n ≥ 10000` and `2C+1 ≤ log n` (so `p ≤ 1`); the numeric fact is `4 log² n + 2 log 2 log n ≤ n` for `n ≥ 10000` via `log x = 4 log x^{1/4}` and `log y ≤ y - 1`. Then `n² e^{-pn/2} ≤ 1/2`.
* `K' = max(log 10000, 2C+1) + 1/(log 2)² + |K|(2C+1) + (3/log 2)²`.
* Branches: at most one matrix: `done`; large: `adaptive_identification` with `X = flat '' 𝓗_n`, `Δ = n` (via `dist_ge` and `hammingDist (flat H) (flat Y) = hdist H Y`), `Σ` over `X.erase` rewritten with `Finset.image_erase` and `flat` injective; else: ask all cells in one round (cost `n²`, `log n ≤ K'`).
* Rounds: `Nat.log 2 (n²/n) = Nat.log 2 n`, `Nat.log 2 n ≤ log n/log 2` (`Real.natLog_le_logb`), so `(Nat.log 2 n + 2)² ≤ (3/log 2)² log² n`.
* The "at most one matrix" branch replaces the brief's negate-a-row argument; the sum hypothesis is only needed when `|X| ≥ 2`.

## Statements believed false or vacuous

None found. `adaptive_hadamard_of_local` is stated for `n ≥ 2` and nonempty `𝓗_n`; the constant `K'` depends on `C` through `LocalCountBound C`, as documented.

## CI runs

| Run id | Content | Duration | Outcome |
|--------|---------|----------|---------|
| 50450667615 | M1 and M5 | 5m31s | success |
