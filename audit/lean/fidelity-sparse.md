# Statement fidelity: `sparse_range` vs Proposition 5.2 (`prop:sparse`)

- Paper: `local-hadamard-counting_release/paper/main.tex`, lines 454-464 (Prop 5.2), 77-82 (Thm 1.2), 466-472 (proof of Thm 1.2).
- Lean: branch `lean-sparse`, file `lean/LocalCount/Sparse/Theorem.lean`; definitions in `lean/LocalCount/Defs.lean` (same ref).
- Scope: the statement only. Lean is not installed, so nothing was built. The proof term `Sparse.sparse_range_proof` (Final.lean:31-35) has the same statement text, so the `exact` closes it with no conversion. `git grep` finds no `sorry` or `axiom` in `lean/LocalCount/Sparse/`. The proof itself was not checked.

Lean statement:

```lean
∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ H : SignMatrix n, ∀ d : ℕ, n ≤ d → d ≤ n ^ 2 →
  Real.log (max 1 (localCount H d : ℝ)) ≤
    C * d * Real.sqrt ((d : ℝ) / n ^ 2) * Real.log (Real.exp 1 / ((d : ℝ) / n ^ 2)) ^ 2
```

Notation below: δ = d/n², L = log(e/δ) = 1 + log(n²/d).

| row | paper | Lean | verdict | note |
|---|---|---|---|---|
| 1. Constant | "There is an absolute constant C such that for every H and n ≤ d ≤ n²" | `∃ C : ℝ, ∀ n, ...` | FAITHFUL | C is chosen before n, H and d, so it is absolute. C is not required to be positive, but that is harmless: the LHS is ≥ 0 and the RHS factors other than C are ≥ 0, so any witness has C ≥ 0 in effect (C ≥ log 2 at n = 1; see row 9). |
| 2. Order n | "every n×n sign matrix" with n ≤ d ≤ n²; no lower bound on n stated (Thm 1.2 has n ≥ 2) | `1 ≤ n` | FAITHFUL | n = 0 is excluded. There the paper's δ = 0/0 is undefined, so the paper's statement implicitly assumes n ≥ 1. The Lean includes n = 1, which is wider than the n ≥ 2 of Thm 1.2. |
| 3. Center H | arbitrary ±1 matrix, not necessarily Hadamard | `H : SignMatrix n` = `Fin n → Fin n → Bool`, arbitrary | FAITHFUL | Nothing restricts H. The docstring on `localCount` says "the center H need not be Hadamard". |
| 4. Range of d | n ≤ d ≤ n²; d is used as an integer distance (T = ⌈√d⌉, "within distance d") | `d : ℕ`, `n ≤ d`, `d ≤ n ^ 2` | FAITHFUL | If d were read as real, N_H(d) = N_H(⌊d⌋). The RHS increases in d for δ < e^{-1/3}, and for larger δ the bound holds trivially once C ≥ e^{1/2} log 2 (row 7). So the real-d reading follows from the ℕ statement after enlarging C. |
| 5. N_H(d) | #{Y ∈ 𝓗_n : Y and H differ in at most d entries}, labelled | `localCount H d = ((hadamards n).filter (hdist H · ≤ d)).card`; `hdist` counts cells where the entries differ; `hadamards n` = univ.filter `IsHadamard` (H Hᵀ = nI over ℤ, via `sgn`) | FAITHFUL | The ≤ d matches "at most d". The count is labelled, with no quotient by row or column symmetries. The paper's proof uses YᵀY = nI. For square matrices that is equivalent to H Hᵀ = nI, which is a fact about the matrices, not a difference between the statements. |
| 6. δ, L, casts, log | δ = d/n², L = log(e/δ), bound C·d·√δ·L², natural log, `log max(1, N)` | `(d:ℝ)/n^2`; `Real.sqrt` of it; `Real.log (Real.exp 1 / ((d:ℝ)/n^2)) ^ 2`; `Real.log (max 1 (↑localCount))` | FAITHFUL | In Lean 4, function application binds tighter than `^`, so `Real.log x ^ 2` = `(Real.log x)^2` = L², not log(x²). In `(d:ℝ)/n^2` the division is in ℝ. Whether n is cast before or after squaring, the value is the same. δ > 0 because d ≥ n ≥ 1, so e/δ ≥ e and L ≥ 1. `Real.log` is natural log, and `Real.exp 1` = e. The `max 1` is present. The factor order is C·d·√δ·L², as in the paper. |
| 7. Vacuity | — | — | FAITHFUL (not vacuous) | Trivial bounds: log N_H(d) ≤ log Σ_{k≤d} C(n²,k) ≤ d·L, and ≤ n² log 2. RHS/(d·L) = C√δ·L → 0 as δ → 0. So the statement has content exactly when C√δL < 1, i.e., for δ below a constant that depends on C. That is the sparse range, where Thm 1.2 uses it. RHS ≥ n² log 2 iff δ^{3/2} L² ≥ (log 2)/C, which fails for small δ. So the statement is **not** trivially true over the whole range. It is trivial only for δ bounded below, d = n² included. |
| 8a. d = n | — | — | FAITHFUL | δ = 1/n, √δ = n^{-1/2}, L = 1 + log n. RHS = C·√n·(1+log n)². This compares with n log(en) (binomial), C n/log n (Thm 1.2) and n² log 2. So the statement is far below each trivial bound and below Thm 1.2 by a factor n^{-1/2} log³ n. The known lower bound for a Hadamard center is log(2n+1), from negating one row or column; that is consistent. |
| 8b. d = n^{3/2} | — | — | FAITHFUL | δ = n^{-1/2}, √δ = n^{-1/4}, L = 1 + ½ log n. RHS = C·n^{5/4}(1+½ log n)². This compares with n^{3/2}(1+½ log n) (binomial) and C n^{3/2}/log n (Thm 1.2), so the ratio to Thm 1.2 is about n^{-1/4} log³ n → 0. A sanity lower bound: permuting about 2√n rows of a Sylvester matrix changes about n^{3/2} entries and gives log N ≈ 2√n log n. That is consistent and far from the RHS. |
| 8c. d = n² | — | — | WEAKER-OK | δ = 1, L = 1, RHS = C n². This is implied by the trivial bound n² log 2 for C ≥ log 2, so it is vacuous at this endpoint and weaker than Blackthorn's bound. This is expected: the paper uses Prop 5.2 only for d ≤ n²/log⁴ n. |
| 8d. Strength needed by Thm 1.2 | for d ≤ n²/log⁴ n: log max(1,N) = O(d/log n), using f(δ) = √δ L² increasing for δ ≤ e^{-3} and f(log^{-4} n) = O((log log n)²/log² n) | same functional form | FAITHFUL | Checked: f'(δ) = (L/(2√δ))(L − 4) > 0 iff δ < e^{-3}. For n ≥ 9, log^{-4} n ≤ e^{-3}, so every d ≤ n²/log⁴ n gives RHS ≤ C d (1 + 4 log log n)²/log² n ≤ C' d/log n. For 2 ≤ n ≤ 8, the trivial bound n² log 2 ≤ C'' d/log n with d ≥ n covers the claim ("for bounded n the claim is trivial"). The Lean statement has exactly the variables, range and center generality that this step needs (any H, ℕ d, n ≥ 1 ⊇ n ≥ 2). |
| 9. Edge n = 1 | allowed (n ≤ d ≤ n² forces d = 1) | allowed (`1 ≤ n`, d = 1) | FAITHFUL | δ = 1, √δ = 1, L = log e = 1, RHS = C. `hadamards 1` contains both 1×1 sign matrices, since (±1)² = 1 = n, so localCount H 1 = 2 and LHS = log 2. The statement requires C ≥ log 2, which is consistent with the proof's witness C = 1000. |
| 10. Edge d = n = n² | only n = 1 | only n = 1 (n = 0 excluded by `1 ≤ n`) | FAITHFUL | This is the same case as row 9. For n = 0, the Lean's 0/0 = 0 and log 0 = 0 would give RHS = 0 and localCount = 1, LHS = 0. So the case would even be true, but it is excluded anyway. |
| 11. Docstring (not the statement) | the proof of Prop 5.2 uses YᵀY = nI, Bernstein and binomial counting; it does not use Lemma 5.1 | docstring: "the proof uses only Lemma 5.1 ... and counting" | MISMATCH (comment only) | `git grep` finds no reference to Lemma 5.1 or a distance lemma in `lean/LocalCount/Sparse/` apart from this docstring line. The docstring sentence appears inaccurate. It does not affect the formal statement. Suggest rewording to "uses only Hadamard orthogonality, a Bernstein/Chernoff bound and binomial counting", or whatever the Lean proof actually uses. |

## Findings

- The formal statement matches Prop 5.2 in quantifier order, absolute constant, center generality, the ≤ d count, δ, L², casts, natural log and `max 1`.
- It is not vacuous. It says more than trivial counting whenever δ is below a constant that depends on C. It is vacuous only near d = n², where the paper does not use it.
- It delivers what the proof of Thm 1.2 needs on d ≤ n²/log⁴ n.
- One non-blocking change: the module docstring credits Lemma 5.1, which neither the paper's proof nor (by grep) the Lean sparse files use.

VERDICT: ACCEPT-WITH-CHANGES (the change is the docstring in row 11 only; the statement itself is accepted as is)
