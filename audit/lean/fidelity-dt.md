# Fidelity audit: decision-tree statements (Lemma 7.4, Corollary 7.5)

Auditor: cold fidelity pass, read-only. Date 2026-12-19.
Lean: branch `lean-dt`, commit `fe4f620`.
Files read: `lean/LocalCount/DecisionTree/{Defs,Theorem}.lean`, `lean/LocalCount/Adaptive/{Defs,Theorem}.lean`,
`lean/LocalCount/Adaptive/Final.lean` (lines 95-103).
Paper: `paper/main.tex`, Theorem 1.9 (`thm:adaptive`, lines 163-172), section 7 run-in heading
"A second application: decision trees" (lines 597-623), Lemma 7.4 (`lem:dtcount`), Corollary 7.5 (`cor:dt`).
Lean was not built (not installed locally). Elaboration claims below come from reading the source, not from running it.

## Row table

| row | paper | Lean | verdict | note |
|---|---|---|---|---|
| 1a | Rooted binary tree; internal nodes query one variable; leaves labelled 0/1; computes `{0,1}^m -> {0,1}` | `DTree m`: `leaf (b : Bool)` and `node (i : Fin m) lo hi`; `eval` follows `hi` when `x i = true`, else `lo` | FAITHFUL | Inputs are `Fin m -> Bool` = `{0,1}^m`. Which child is called `hi` is a naming choice and does not affect the class. |
| 1b | Depth at most t: every root-to-leaf path makes at most t queries | `depth (leaf) = 0`, `depth (node) = max lo.depth hi.depth + 1` | FAITHFUL | By induction, `depth T` is the maximum number of internal nodes on a root-to-leaf path, so `depth T <= t` iff every path has at most t queries. |
| 1c | `DT_t(m)` = functions computed by trees of depth at most t | `DT m t = univ.filter (fun f => ∃ T, T.depth <= t ∧ T.eval = f)` | FAITHFUL | It is a set of functions (truth tables), not trees, and it is cumulative over depths `<= t`, as in the paper. **Repeated variables:** the paper does not forbid them either ("internal nodes query one variable"), so Lean matches the text literally. Under the stricter reading (no variable repeated on a path), the class is the same. Pruning: at a node querying `x_i` where `x_i` was already answered `b` higher on the path, replace the subtree by its `b`-child. Every input that reaches the node has `x_i = b`, so `eval` is unchanged, and depth does not increase. Induct on the number of such nodes. `m = 0` is harmless: `Fin 0` is empty, so only leaves exist and `DT 0 t` is the two constants. |
| 1d | Function identified with its truth table, a word of length `2^m`; coordinate query = membership query | Word type `(Fin m -> Bool) -> Bool`, index type `ι = Fin m -> Bool` with `Fintype.card ι = 2^m`; `Strategy ι` asks finsets of points `x` and receives `f x` | FAITHFUL | Querying coordinate `x` of the word `f` returns `f x`, which is a membership query. `Strategy.result` can depend on `f` only through queried values: `next` receives only `fun i : Q => f i`, and `done y` is constant. So the strategy has no channel that leaks `f`. |
| 2 | Distinct members of `DT_t(m)` satisfy `μ >= 2^{-t}`, with `μ = d/2^m` (paper hypotheses: `m >= 1`, `t >= 0`) | `dt_dist : f ∈ DT m t → g ∈ DT m t → f ≠ g → 2^m <= 2^t * hammingDist f g` (in ℕ) | FAITHFUL (hypotheses slightly weaker; OK) | `d/2^m >= 2^{-t}` iff `2^t d >= 2^m`. This is exact cross-multiplication in ℕ with no division, so nothing is truncated. **t >= m:** the paper's inequality says `d >= 2^{m-t} <= 1`, which means `d >= 1` because `d` is an integer. Lean's `2^m <= 2^t d` holds iff `d >= 1` when `t >= m`. Both say exactly `f ≠ g`. Lean drops `m >= 1`. The `m = 0` case is true (two constants at distance 1), so the Lean statement is a correct, slightly stronger form. |
| 3a | `μ(F,g) < (k+1)2^{-t-1}` | `(hammingDist F g : ℝ) < (k + 1) * 2 ^ m / 2 ^ (t + 1)` | FAITHFUL | The left side is ℝ, so `binrel%` elaborates the whole tree in ℝ (`↑k + 1`, real `2^m`, real division). There is no ℕ floor division. `d/2^m < (k+1)/2^{t+1}` iff `d < (k+1)2^m/2^{t+1}`. |
| 3b | Hypotheses `m >= 1`, `t >= 0`, integer `k >= 0` | `(hm : 1 <= m) (t k : ℕ)` | FAITHFUL | `m >= 1` is necessary. At `m = 0`, `t, k >= 1`, the bound `(2·0^t)^k = 0`, but `g = F` constant is counted. So the hypothesis is not decorative. |
| 3c | at most `(2(6m)^t)^k` functions | `card (cast to ℝ) <= (2 * (6 * (m:ℝ)) ^ t) ^ k` | FAITHFUL | Same expression. At `k = 0` the bound is 1, which matches the uniqueness step of the paper's proof. |
| 3d | "For every `F : {0,1}^m -> {0,1}`" (`F` arbitrary, not required to be in `DT`), count over `g ∈ DT_t(m)` | `F : (Fin m -> Bool) -> Bool` universally quantified; `(DT m t).filter (...)` | FAITHFUL | `F` is arbitrary. Only `g` ranges over `DT m t`. |
| 4a | "`K >= 1` is the constant of Theorem 1.9 (enlarged to 1 if necessary)" | `∃ K : ℝ, 1 <= K ∧ ∀ m t, ...` | WEAKER-OK | Theorem 1.9 is itself existential in both the paper and Lean (`adaptive_identification`; the proof picks `1188` at `Final.lean:103`). So "the constant of Theorem 1.9" adds no content beyond "some absolute constant". The conclusion is monotone in `K`, so the side condition `1 <= K` is harmless. The weakening loses only the link to the specific `K` (1188 in the formal proof). The `O(t 2^t log m)` content survives because `K` is uniform (row 4g). |
| 4b | at most `min{2^m, 2^{t+1}K(t log(6m) + log 4)}` queries, `log` natural | `(S.cost f : ℝ) <= min ((2:ℝ)^m) ((2:ℝ)^(t+1) * K * (t * Real.log (6 * m) + Real.log 4))` | FAITHFUL | The paper's proof uses `(1-p)^d <= e^{-pd}` and `p 2^{m-t-1} = log A_t + log 2`, so `log` is natural. `Real.log` matches. `6 * m` and `t` are coerced to ℝ. Both bounds hold simultaneously for the same `S`, which is what the paper's "minimum" means (pick the full query when `Kp >= 1`, otherwise the Theorem 1.9 strategy). |
| 4c | at most `(t+2)^2` rounds | `S.rounds f <= (t + 2) ^ 2` (ℕ) | FAITHFUL | Derivable from the formal Theorem 1.9. For `t <= m` take `Δ = 2^{m-t}`: then `2^m / Δ = 2^t` and `Nat.log 2 = t`. For `t > m` take `Δ = 1`, which gives `(m+2)^2 <= (t+2)^2`, or use the one-round full query. |
| 4d | "identifies every `f ∈ DT_t(m)`" | `∀ f ∈ DT m t, S.result f = f ∧ ...` | FAITHFUL | The order `∃ S, ∀ f` is correct: one strategy serves all targets. |
| 4e | cost = largest number of queries over targets (Theorem 1.9's model) | `Strategy.cost`: sum of `Q.card` along the path of `f`, counted with multiplicity; the bound is required for each `f` | FAITHFUL | A bound for every `f` is the same as a bound on the maximum. This is the same `Strategy`/`cost`/`rounds` as the formal Theorem 1.9, so the corollary is literally an instance of that model. |
| 4f | `m, t >= 1` | `1 <= m → 1 <= t →` | FAITHFUL | `t = 0` (constants, one query) is excluded in both. |
| 4g | Non-vacuity, quantifier order | `∃ K` before `∀ m t` | FAITHFUL, not vacuous | `K` is uniform over `m, t`. For fixed `K` and `t`, the second term is `Θ_t(log m)`, while querying everything costs `2^m`. For large `m` the minimum is the second term, so the statement asserts a strategy with cost `O_t(log m) ≪ 2^m`. A huge `K` cannot make it trivial, because `K` is chosen before `m`. A huge `K` makes the statement trivial only for `(m, t)` with `2^m <= 2^{t+1}K(t log 6m + log 4)`, i.e. roughly `m - t <= log2(K t log m)`. That is exactly how far an `O(·)` statement reaches, so the content is that of the paper. Sanity check against the information lower bound: at `t = 1`, `|DT_1(m)| = 2m + 2`, so `log2(2m+2)` queries are necessary, and `4K(log 6m + log 4)` is consistent with that. |
| 5 | "In particular `O(t 2^t log m)` queries suffice for `m >= 2`" | not stated | WEAKER-OK (implied) | For `m >= 2`: `log(6m) = log 6 + log m <= (1 + log 6/log 2) log m < 3.59 log m`, and `log 4 = 2 log 2 <= 2t log m`. So `t log(6m) + log 4 <= 5.59 t log m`, and the cost is `<= 11.2 K t 2^t log m`. This is elementary real arithmetic on top of `dt_identification`. Pinning it is optional (text below). |

## Truth check of the pinned statements (evidence, not proof)

A false pinned statement could never be proved, so I enumerated small cases with Lean's semantics. Repeated variables
were allowed, and `lo`/`hi` were taken as functions on the full cube. The script is
A small script, run with Python 3 in a virtual environment (not published).

- `dt_dist`: every pair in `DT m t` for `m <= 3, t <= 4` and for `m = 4, t <= 2`. No violation.
- `dt_count`: every `F` on the cube and `k = 0..5`, same ranges. No violation. Examples of maximum count against bound:
  `m=4, t=2, k=2` gives 37 against `48^2`; `m=3, t=3, k=2` gives 9 against `(2·18^3)^2`.
- The class sizes agree with hand counts where those are easy, e.g. `|DT_1(m)| = 2m+2` for `m = 1..4`.

These are small-case checks. They are not evidence for large `m` or `t`.

## Note for the prover (not a fidelity defect)

The paper's induction for `dt_count` passes to restrictions on `m' - 1` variables and keeps `A_t` in terms of the
original `m`. The Lean `DT` is indexed by `Fin m` and has no variable-elimination map. A proof will need either such
a map, or a reformulation that stays inside `Fin m`: take restrictions `g_b(x) = g(x[i := b])` on the full cube,
measure distance on a half-cube, and strengthen the induction to "for every `m' <= m`". The statement itself does not
need to change.

## Suggested statement changes

No change is required.

Optional addition (row 5), to pin the paper's "in particular" sentence:

```lean
/-- **Corollary 7.5, asymptotic form.** For `m ≥ 2`, `O(t 2^t log m)` membership queries suffice. -/
theorem dt_identification_bigO :
    ∃ C : ℝ, ∀ m t : ℕ, 2 ≤ m → 1 ≤ t →
      ∃ S : Adaptive.Strategy (Fin m → Bool), ∀ f ∈ DT m t, S.result f = f ∧
        (S.cost f : ℝ) ≤ C * t * (2 : ℝ) ^ t * Real.log m ∧
        S.rounds f ≤ (t + 2) ^ 2 := by
  sorry
```

Optional, only if the paper's parenthetical about `K` should be checked against the formal constant: a variant of
`dt_identification` with `K` replaced by the literal `1188`. This works only if the Theorem 1.9 proof exposes that
value as a named lemma. Currently `1188` appears only inside the proof of `adaptive_identification_main`, so this
would need a refactor and is not recommended for the pinned statement.

VERDICT: ACCEPT
