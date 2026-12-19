# Proposition 5.2 (sparse range): Lean report

Statement `LocalCount.sparse_range` (lean/LocalCount/Sparse/Theorem.lean) is unchanged; its proof
delegates to `LocalCount.Sparse.sparse_range_proof` (Sparse/Final.lean). Constant `C = 1000`.
Lemma 5.1 is not needed by this proof.

## Modules
- Chernoff: `chernoff_count`, `chernoff_abs` (counting Chernoff over `Fin s -> Fin n`, via
  `Finset.sum_pow'` and `|exp u - 1 - u| <= u^2`), `sum_seq_coord`, `exists_good_seq` (Markov).
- Guess: `guess_err_count`: for Hadamard `X`, row `i`, reference `r` with <= T disagreements,
  #{J : rule errs at c} <= 2 n^s exp(-s/(16T)). Uses row and column orthogonality (Gram identities).
- Binom: `capSets_card_le`: #{X subset U, |X| <= k} <= exp(a(1+log(|U|/a))) for k <= a <= |U|.
- Pass: one decoding pass `stepDec` and `stepDec_eq` (exact recovery given the error list),
  expected sizes `sum_PP_le`, `sum_EE_le`.
- Code: code tuple, `decode_codeOf` (decoder inverts the code for every Y), `count_le_box`.
- Arith: `key_arith` (n(1+log n) <= 2 d L), `total_le` (code length <= 1000 q^3 L^2 / n).
- Main: `boxF_card_le`, `main_bound` for 100 d <= n^2. Final: assembly; for 100 d > n^2 uses
  N <= 2^(n^2) (right side >= n^2).

## Deviations from the paper
- Parameters: s = ceil(32 T L), thresholds 4sd/n and 8d^2/n^2, T = ceil(sqrt d); Chernoff replaces
  Bernstein with lambda = 1/(4T), giving per-side error exp(-s/(16T)).
- The sample (J, K) is chosen per Y and recorded in the code (cost 2 s log n), as the paper's
  "some choice of samples" requires. Heavy rows are handled by the column pass, as in the paper.
- No gap found in the paper's argument; the d log(en^2/d) >= n log(en) step is replaced by
  `key_arith` (constant 2).

## CI
- Run 50505469154 (dev build; Chernoff, Guess, statement): built, no errors.
- Run 50509345245 (dev build of all modules): all Sparse modules built, no errors, no sorry.
- Run 50510729101 (final, all steps incl. "Sparse range standalone (always strict)"): green; sparse_range depends only on propext, Classical.choice, Quot.sound.
