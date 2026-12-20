# Fidelity audit L1b: statements added after the previous fidelity pass

Auditor: cold, statements only (no proof files, no earlier verdicts read). Lean not built.
Sources: `paper/main.tex` (Thm 1.1 `cor:recovery`, Thm 1.2 `thm:main`, Cor 1.5 `cor:predict`,
Cor 1.6 `cor:equiv`, and their proofs in Section 6); branch `lean`, files
`lean/LocalCount/Defs.lean` and `lean/LocalCount/Statements.lean`.

## Per-statement table

| ID | Lean decl | paper item | relation | evidence | must-fix? |
|----|-----------|------------|----------|----------|-----------|
| S1 | `predict_of_count` | Cor 1.6, "only if" (counting ⇒ prediction) | EQUAL | See S1 below. Paper's proof ("Conversely, suppose log\|H_n\|=o(N_n)...") uses only the entropy chain rule, `h(p) ≥ 2 log2 min(p,1-p)` and `H(X)=log\|H_n\|`; no Thm 1.2. So omitting `LocalCountBound` is correct. Label "direction ⇒" matches the order of the paper's iff (count on the left). | no |
| S2 | `count_of_predict` | Cor 1.6, "if" (prediction ⇒ counting) | EQUAL (conditional on Thm 1.2 as hypothesis `hC`) | Paper's proof applies Cor 1.5 with F=H_n, which uses Thm 1.2. Hypotheses `hb`, `he` are exactly "b_n=o(N_n)" and "e_{b_n}(n)→0" along S. `hinf` is not needed for this direction (harmless). | no |
| S3 | `count_iff_predict` | Cor 1.6 | EQUAL (conditional) | Assembled from S1, S2; orientation matches the paper's statement. Filter, o(N_n), e_b checked below. | no |
| S4 | `badSets`, `recovery_bernoulli_of_local` | Thm 1.1, model 2 | EQUAL (conditional; C' = 2C as in the paper's proof) | The sum is exactly P(observed set is bad) under independent inclusion with prob. q: `Fintype.card (Cell n) = n²`, P(set = M) = q^\|M\|(1-q)^{n²-\|M\|}, and `badSets` is exactly the failure event. Range: see S4 below. | no |
| S5 | `recovery_replacement_of_local` | Thm 1.1, model 3 | EQUAL (conditional) | Draw sequences are `f : Fin s → Cell n`, s = ⌈q n²⌉₊; there are (n²)^s, each of probability (n²)^{-s}; the observed set is `univ.image f`. So count ≤ n²e^{-qn/2}(n²)^s ⇔ probability ≤ n²e^{-qn/2}. Since q > 0 (S4), `⌈q n²⌉₊` = ⌈q n²⌉; q ≤ 1 gives s ≤ n². | no |
| S6 | Defs used by S1–S5 | Section 1 definitions, Thm 1.2 | EQUAL | See S6 below. No vacuity, no off-by-one, sign/log conventions correct. | no |

## Details

### S1, S3: filter, o(N_n), hypotheses

- `atTop ⊓ 𝓟 S` with `S.Infinite` is a non-trivial filter; `Tendsto u (atTop ⊓ 𝓟 S) (𝓝 0)` is
  "u_n → 0 as n → ∞ in S". (If S were finite the filter is ⊥ and both sides hold trivially, so the
  iff would still not be false; `hinf` rules this out anyway.)
- `log|H_n| = o(N_n)` ↔ `Real.log card / Nscale n → 0`: N_n > 0 for n ≥ 2, and `hex` gives
  card ≥ 1 on S, so the Lean ratio is the paper's ratio (and nonnegative). Values off S, and
  Lean's junk values `Real.log 0 = 0`, `x/0 = 0` at n ≤ 1, are not seen by the filter.
- `b : ℕ → ℕ` defined on all of ℕ, constrained only along S: same as a sequence (b_n)_{n∈S}.
- Degenerate `predErr` at b ≥ n² (value 0: for b > n² `powersetCard` is empty and the
  denominator has `choose = 0`; for b = n² the inner sum and `n² - b` are both 0). This cannot be
  exploited in S1: `b n / Nscale n → 0` and `Nscale n ≤ n²` for n ≥ 3 force `b n < n²`
  eventually along S. In S2 the same fact puts b_n in the range 0 ≤ b < n² of Cor 1.5. So the
  Lean `∃ b` and the paper's "there are b_n = o(N_n)" coincide.

### S1, S2: `predErr` = e_b of Cor 1.5 with F = H_n

- `cls F M X` = members of F agreeing with X on M (the posterior support given (M, X|_M)).
- In `errMass F M c`, each X in a class K contributes min(#plus, #minus)/|K|; summing over the
  |K| members gives min(#plus, #minus) per class. So `errMass F M c / |F|` =
  Σ_classes min(#plus,#minus)/|F| = Bayes (least possible) error at c given (M, X|_M), X uniform.
  `|cls F M X| ≥ 1` because X ∈ cls (X ∈ F), so no division by zero.
- `predErr F b` divides Σ_{M, \|M\|=b} Σ_{c ∉ M} errMass by |F| · C(n², b) · (n² − b): uniform M of
  size b, uniform unrevealed c, uniform X. This is e_b as defined in Cor 1.5 (the predictor sees
  (M, X|_M) and the queried cell c, as in the paper's proofs: Ĥ takes a most likely value at every
  unrevealed cell; p_j conditions on c_{j+1}).
- Small check (n = 2, F = H_2, |H_2| = 8, all b = 0..4): the Lean formula and a direct per-class
  Bayes-error average agree exactly (1/2, 1/2, 1/2, 0, 0). Small script run locally (not published).

### S2: what the hypotheses must supply

Cor 1.5 with F = H_n needs n ≥ 2, F nonempty (`hex`), 0 ≤ b_n < n² (from `hb`, above). Then
log|H_n| ≤ b_n log2 + log(n²+1) + C(n + (n² − b_n)e_{b_n})/log n, each term o(N_n) using
e_{b_n} ≥ 0, (n² − b_n) ≤ n², `he`, `hb`. Lower side: log|H_n| ≥ 0 from `hex`. The Lean
statement is therefore provable from Cor 1.5 and is not stronger than the paper.

### S4, S5: range of q and n

- `hq : 2C/log n ≤ q`, `hq1 : q ≤ 1`, `hn : 2 ≤ n` match q ∈ [C'/log n, 1], n ≥ 2, with C' = 2C
  (the value the paper's proof gives). The paper's "there is an absolute constant C'" follows by
  taking C from Thm 1.2; the Lean form, for every C with `LocalCountBound C`, is the conditional
  version of the same statement.
- q > 0 is not a hypothesis, but it follows from `hC`: at n = 2, d = 4, any H ∈ H_2 has
  `localCount H 4 = |H_2| = 8`, so `LocalCountBound C` forces log 8 ≤ 4C/log 2, i.e.
  C ≥ (log 2)(log 8)/4 > 0; with log n > 0 this gives q ≥ 2C/log n > 0. So negative q (where
  `q^|M|(1-q)^{...}` would not be a probability law and `⌈·⌉₊` would clip to 0) is excluded.
- If 2C/log n > 1 the hypotheses are jointly unsatisfiable for that n; the paper's interval is
  then empty too. This is the paper's own small-n vacuity, not a Lean artifact.
- q = 1: `(1 - 1)^0 = 1` in Lean, so the model-2 sum is the indicator that `univ` is bad, which is
  false (agreeing everywhere means Y = H). Consistent with the probability semantics.
- Observed set in model 3 is the set of distinct drawn cells (`image f`); repeated draws are
  correctly collapsed.

### S6: definitions

- `SignMatrix n = Fin n → Fin n → Bool`, `sgn true = 1`, `sgn false = -1`. Consistent use: only
  `IsHadamard` reads signs; `hdist`, `AgreeOn`, `cls`, `errMass` compare Booleans, which is
  convention-independent. `errMass` filters `= true` / `= false`; min is symmetric, so fine.
- `IsHadamard`: Σ_k sgn(H i k) sgn(H j k) = n δ_{ij}, i.e. HHᵀ = nI. Correct.
- `hadamards n` labelled (no quotient). Matches "all counts are labelled".
- `hdist` = number of differing cells; `localCount H d` = #{Y ∈ H_n : hdist H Y ≤ d}, center
  any sign matrix. Matches N_H(d).
- `AgreeOn M X Y` = agreement on every cell of M. Correct.
- `Nscale n = n²/Real.log n`, natural log. Correct.
- `LocalCountBound C`: ∀ n ≥ 2, ∀ sign matrix H, ∀ d ∈ ℕ with n ≤ d ≤ n²,
  log max(1, N_H(d)) ≤ C d / log n. Quantifier order matches Thm 1.2 (C outside, uniform in
  n, H, d). Natural d loses nothing: N_H(d) = N_H(⌊d⌋) for real d and C ≥ 0. Not vacuous in
  the sense of contradictory: for n with H_n = ∅ the left side is 0; satisfiability for one C
  is the content of Thm 1.2 (`local_count`, tier L4). It cannot be satisfied for trivial reasons
  (the trivial bound N_H(d) ≤ 2^{n²} at d = n would need C ≥ n log 2 · log n), so it is a genuine
  hypothesis.
- `Cell n = Fin n × Fin n`, card n². `cls`, `errMass`, `predErr` as above.

## Findings outside the must-fix class

- cosmetic C1: `count_of_predict` carries `hinf` though the direction does not need it. Harmless;
  keeping it makes the signature mirror `count_iff_predict`.
- cosmetic C2: positivity of q in S4/S5 is implicit (derived from `hC`, argument above). Adding
  `(hq0 : 0 < q)` would make the probability semantics self-evident to a reader, at no cost in
  fidelity; not required.
- cosmetic C3: the `predErr` docstring says "Meaningful for `b < n²`"; it could add that the value
  is 0 for b ≥ n², and that the statements using it force b < n² eventually.

## Coverage

Checked: S1 `predict_of_count`, S2 `count_of_predict`, S3 `count_iff_predict`, S4 `badSets` +
`recovery_bernoulli_of_local`, S5 `recovery_replacement_of_local`, S6 the definitions
`SignMatrix`, `Cell`, `sgn`, `IsHadamard`, `hadamards`, `hdist`, `localCount`, `AgreeOn`,
`Nscale`, `LocalCountBound`, `cls`, `errMass`, `predErr`. Not in scope and not judged:
`recovery_of_local`, `badMasks`, `all_targets`, `pigeonhole*`, `prediction_of_local`,
`MaskLaw`, `smallClassMass`, `dist_ge`, `local_count` (beyond its use of `LocalCountBound`).
Proof files not read, per brief.

```
VERDICT: ACCEPT
must_fix: 0   should_fix: 0   cosmetic: 3
coverage: 6/6
```
