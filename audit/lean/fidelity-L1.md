# Statement-fidelity audit, tier L1

Auditor: cold statement-fidelity pass (no proving). Date: 2026-12-18.

Inputs: `paper/main.tex` (Thm 1.1, Thm 1.2 with N_H(d), Prop 1.3, Prop 1.4, Cor 1.5 with e_b,
Cor 1.6, Lemma 5.1); `lean/LocalCount/Defs.lean` (98 lines); `lean/LocalCount/Statements.lean`
(97 lines) in `lean/` of this repository (branch `lean` at the cited commit).

Method. Lean is not installed, so nothing was type-checked or elaborated. Every judgement below
comes from reading the files against the pinned Mathlib source (f6cd0673). I confirmed these
Mathlib facts in that source: `Real.log_zero : log 0 = 0`, `Real.log_one`, the notation
`⌈a⌉₊ => Nat.ceil a`, `Finset.powersetCard`, and the instance `Finset.fintype`. That instance
means `∑ M, w M` in `MaskLaw` runs over every finset of cells. I formed the judgements below
before reading the module docstring of Statements.lean. The comparison with that docstring is
in §5.

Small numerical checks were run locally in a virtual environment; the
scripts are not published.
- `predErr`, implemented exactly as in Defs.lean, matches a brute-force Bayes error. The brute
  force builds the joint law of (M, c, X|_M, X_c) and sums the per-observation minimum. They
  agree to 1e-12 on 5 random families of 2×2 sign matrices for b = 0..3. At b = n², `predErr`
  returns 0.
- |𝓗_2| = 8 and |𝓗_4| = 768. Over all 2^16 centres at n = 4, `LocalCountBound C` requires
  C ≥ 1.395 (binding at d = 4, where max_H N_H(4) = 56). At n = 2 it requires C ≥ 0.360.
  So the hypothesis is consistent with every small case checked, and it forces C > 0 (see D9).

## 1. Definitions

| # | Lean | Paper notion | Verdict | Edge cases / notes |
|---|---|---|---|---|
| D1 | `SignMatrix n := Fin n → Fin n → Bool` | n×n ±1 matrix | equal | Bijective with ±1 matrices via `sgn`. n = 0 gives the single empty matrix. |
| D2 | `sgn` | true ↦ +1, false ↦ −1 | equal | — |
| D3 | `IsHadamard` | H Hᵀ = nI | equal | Entrywise Σ_k sgn·sgn = n·δ_ij is exactly HHᵀ = nI. n = 0: the empty matrix is (vacuously) Hadamard. n = 1: both 1×1 matrices are Hadamard. The paper never uses n ≤ 1, and no statement below changes because of these cases. |
| D4 | `hadamards n` | 𝓗_n, labelled | equal | No quotient by row or column symmetries, matching "all counts are labelled". |
| D5 | `hdist` | number of differing entries | equal | — |
| D6 | `localCount H d` | N_H(d) | equal | H is any sign matrix and d : ℕ (the paper's d ≥ 0). |
| D7 | `AgreeOn M X Y` | "X = Y on M" | equal | Empty M: always true, which is correct. |
| D8 | `Nscale n = n²/log n` | N_n | equal for n ≥ 2 | n = 0: 0/log 0 = 0/0 = 0. n = 1: 1/log 1 = 1/0 = 0. It appears only in `atTop` limits and in `pigeonhole_large_count`. The limits ignore finitely many n. In `pigeonhole_large_count` at n ≤ 1, hb forces b = 0, so μ is the point mass on ∅, and the conclusion holds outright: n = 0 gives 1 ≤ 1, n = 1 gives 0 ≤ 2. Nothing becomes vacuous or false. |
| D9 | `LocalCountBound C` | Thm 1.2 with constant C | equal | ∀ n ≥ 2, ∀ H, ∀ d ∈ ℕ with n ≤ d ≤ n²: log max(1, N_H(d)) ≤ C·d/log n. `C * d / Real.log n` parses as (C·d)/log n. log n > 0 because n ≥ 2, so no division by zero. **C is not degenerate:** the left side is ≥ 0 and the right side is < 0 when C < 0. C = 0 fails at n = 2, d = 4 (N = 8). So any witness has C > 0. **Natural vs real d:** for real d ∈ [n, n²], N_H(d) = N_H(⌊d⌋), and C⌊d⌋ ≤ Cd because C > 0. So the ℕ form is equivalent to the real form. The quantifier ∃C ∀n ∀H ∀d (in `local_count`) matches "absolute constant". |
| D10 | `badMasks H s` | failure event, model 1 of Thm 1.1 | equal | Sets of exactly s cells on which some Y ∈ 𝓗_n with Y ≠ H agrees with H. If s > n², the set is empty, but s = ⌈qn²⌉₊ ≤ n² because q ≤ 1. |
| D11 | `cls F M X` | {Y ∈ F : Y = X on M} | equal | X ∈ F implies X ∈ `cls F M X`, so the class is nonempty. |
| D12 | `errMass F M c` | \|F\| · Bayes error at cell c given (M, X\|_M) | equal | Given X\|_M with class K, X is uniform on K, and the best predictor errs with probability min(#+, #−)/\|K\|. P(K) = \|K\|/\|F\|, so the Bayes error is Σ_K min/\|F\| = (1/\|F\|) Σ_{X∈F} min(K(X))/\|K(X)\|. The denominator is never 0 for X ∈ F (D11). **Ties:** `min` gives the error of every tie-break, so tie handling is irrelevant. Checked numerically (see Method). |
| D13 | `predErr F b` | e_b of Cor 1.5 | equal for 1 ≤ \|F\| and b < n² | The value is Σ_{M ∈ (cells choose b)} Σ_{c ∉ M} errMass / (\|F\| · C(n², b) · (n² − b)). This is the Bayes error for the pair (M, c), with M uniform among b-sets and c uniform on the unrevealed cells, when predicting X_c from (M, c, X\|_M). The predictor may depend on c and on M, as in the paper, whose proof sets E D′ = (n² − b)e_b. **x/0 = 0 conventions:** b = n² makes the factor n² − b zero, so the value is 0. For b > n², `powersetCard` is empty, so the numerator is 0 and C(n², b) = 0, giving 0. For F = ∅ the value is 0. So `predErr = 0` whenever b ≥ n². The paper defines e_b only for b < n². Whether this convention can be exploited is checked under S9; it cannot. |
| D14 | `MaskLaw n b` | law of "a random set of at most b cells independent of X" | equal | Nonnegative weights on `Finset (Cell n)` that sum to 1 and are supported on card ≤ b. Every random set has such a law, because the space is finite. Independence from X is built into the type, which has no X argument, so the joint law is w(M)/\|F\|. Instances exist for every n and b, for example the point mass on ∅, or the uniform law on `powersetCard b univ` when b ≤ n². The empty mask is allowed, matching "at most b". |
| D15 | `smallClassMass μ F B` | \|F\| · P(#{Y ∈ F : Y = X on M} ≤ B) | equal | Σ_M w(M) · #{X ∈ F : \|cls\| ≤ B} = \|F\| · Σ_M w(M) · P(\|cls\| ≤ B \| M = m). With B = 1 this is \|F\| · P(X is determined), since \|cls\| ≥ 1. F = ∅ gives 0. |

## 2. Statements

| # | Lean | Paper | Verdict | Reason |
|---|---|---|---|---|
| S1 | `dist_ge` | Lemma 5.1 | equal | Same hypotheses and the same conclusion, n ≤ hdist. At n = 0 the hypotheses force H = Y, so the statement is vacuous there, but the paper does not consider n = 0. At n = 1 it is true: the two 1×1 matrices are at distance 1. |
| S2 | `recovery_of_local` | Thm 1.1, conditional on Thm 1.2 | **weaker** | (a) **Model 1 only.** The paper also claims the Bernoulli(q) model and ⌈qn²⌉ draws with replacement. The docstring documents this omission. (b) Model 1 is rendered exactly: card(badMasks)/C(n², s) is the failure probability for a uniformly random s-set, and the statement multiplies through by C(n², s). (c) **C′ = 2C** matches the paper's proof (§6). For each fixed n, the hypothesis q ≥ 2C/log n has the paper's form. C > 0 is forced (D9), so q > 0 and ⌈qn²⌉₊ = ⌈qn²⌉. (d) The q-range is empty when log n < 2C. The paper's range is empty in the same cases, so this is faithful, not a new vacuity. (e) **Quantifiers.** The statement has the form ∀C (LCB C → ∀n ∀H ∀q …). Since LCB is monotone in C, this combines with `local_count` to give ∃C′ ∀n ∀H ∀q, which is the paper's order. The mask law (uniform on s-sets) depends only on (n, q), never on H, so it is independent of H. (f) The derivation goes through: Σ_Y P(M avoids the differing cells) ≤ Σ_{d=n}^{n²} N_H(d)·C(n²−d, s)/C(n², s) ≤ Σ e^{Cd/log n − qd} ≤ n²e^{−qn/2}, using `dist_ge` and d ≤ n². (g) The "In particular" sentence after Thm 1.1 (q = C′/log n, n ≥ e^{C′}) is not stated. That is cosmetic, since it is a direct instance. |
| S3 | `all_targets` | Prop 1.3 | equal | For \|M\| ∈ ℕ, the condition 4\|M\| ≤ n² is equivalent to \|M\| ≤ n²/4. The hypotheses n ≥ 2 and 𝓗_n ≠ ∅ match the paper. The second sentence ("Hence no set … fixed or random …") is not stated. It is a one-line consequence, so this is cosmetic. |
| S4 | `pigeonhole` | Prop 1.4, main inequality | equal | This is the paper's inequality multiplied by \|F\| > 0 (D15). F ranges over arbitrary sign matrices, as in the paper. "M independent of X, at most b cells" is exactly `MaskLaw n b` (D14). B is real with B ≥ 1. The hypotheses `hF` and `hB` are not needed for truth (B < 1 gives 0 on the left). That is harmless. |
| S5 | `pigeonhole_small_count` | Prop 1.4 (i) | stronger (benign) | The paper's hypothesis is "a random set of b_n cells". Lean accepts any law on sets of at most b_n cells, which is a larger class of hypotheses, so the theorem is stronger. "Determines X with probability ≥ p" is `p·|𝓗_n| ≤ smallClassMass (μ n) 𝓗_n 1`. **Empty orders:** at n with 𝓗_n = ∅ both sides are 0, so `hsucc` holds automatically. That matches the paper's "for all sufficiently large n with 𝓗_n ≠ ∅". The conclusion uses log max(1, ·), which is 0 at empty orders, so the paper's undefined log 0 cannot be exploited. μ depends only on n, never on X. The limit b_n/N_n → 0 is o(N_n). |
| S6 | `pigeonhole_large_count` | Prop 1.4 (ii) | equal | Pointwise in n: for each n ∈ 𝒩 the paper's claim uses only the hypothesis at that n, so the infinite set is immaterial. The bound b ≤ cN_n/(2 log 2) and the conclusion P ≤ e^{−cN_n/2}, multiplied by \|𝓗_n\|, match. Edge cases n ≤ 1 are covered in D8. The interpretive sentence "On 𝒩, Theorem 1.1 is optimal up to the constant" is not stated, which is cosmetic. |
| S7 | `prediction_of_local` | Cor 1.5, conditional on Thm 1.2 | equal | Hypotheses n ≥ 2, ∅ ≠ F ⊆ 𝓗_n, b < n². The conclusion is identical, with `predErr` = e_b (D13). The paper's proof applies Thm 1.2 at d = max(n, D′) with D′ ≤ n² − b, so d ∈ [n, n²], inside the range of `LocalCountBound`. The centre Ĥ is a non-Hadamard sign matrix, which `LocalCountBound` allows. The C is the same as in Thm 1.2, as the paper says ("with C from Theorem 1.2"). |
| S8 | `count_iff_predict` | Cor 1.6, conditional on Thm 1.2 | equal (as a conditional) | **Filter.** `atTop ⊓ 𝓟 𝒩` is "n → ∞ within 𝒩". It is NeBot because 𝒩 is infinite (`hinf`). Without `hinf` the filter would be ⊥ and both sides trivially true, so `hinf` is the right guard. The values b n for n ∉ 𝒩 are irrelevant. **b n ≥ n² cannot trivialize the right side:** for n ≥ 2, b n ≥ n² implies b n/N_n ≥ log n. So b n/N_n → 0 forces b n < n² eventually along the filter, and the predErr = 0 convention (D13) is never reached in the limit. **Left side:** log \|𝓗_n\| with \|𝓗_n\| ≥ 1 on 𝒩, so log 0 does not arise. **Use of hC:** the paper uses Thm 1.2 only in the ⇐ direction (prediction ⇒ small count, through Cor 1.5). The ⇒ direction uses the chain rule plus h(p) ≥ 2 log 2·min(p, 1−p), and needs no hypothesis. The Lean statement puts `hC` over the whole iff. That is weaker than necessary for ⇒ but not unfaithful. A split is recommended (cosmetic). |
| S9 | `local_count` | Thm 1.2 | equal | ∃C, LCB C. See D9: absolute constant, log max(1, ·), the full range n ≤ d ≤ n², natural log, and arbitrary sign-matrix centres. |

### Specific checks requested

- **`predErr` = e_b.** Yes, for b < n² and F ≠ ∅ (D12, D13, plus the numerical check).
- **`smallClassMass μ F B ≤ 2^b B` is the main inequality times |F|.** Yes (D15, S4).
  **`MaskLaw` models "a random set of at most b cells independent of X".** Yes (D14).
- **Sampling models in `recovery_of_local`.** One of three is formalized (S2a). **C′ = 2C**
  matches the proof. **⌈qn²⌉₊** equals the paper's ⌈qn²⌉ because q > 0.
- **`count_iff_predict`.** The filter is correct. b n ≥ n² is excluded eventually. `hC` is wider
  than the paper's use, which is harmless (S8).
- **`LocalCountBound` is faithful to Thm 1.2**, including log max(1, ·) and the d range (D9).
- **Quantifier order and law independence** (author adjustment #3, as it applies to L1). Every
  mask law here (`MaskLaw`, uniform s-sets, `μ : ∀ n, MaskLaw n (b n)`) is a function of public
  data (n, b, q) only. No statement allows the law to depend on the target. The L3 item, the
  minimax law of Lemma 3.3, is outside this audit.

## 3. Non-vacuity

| Theorem | Hypotheses satisfiable? |
|---|---|
| `dist_ge`, `all_targets` | Unconditional. 𝓗_n ≠ ∅ holds at n = 2 and n = 4 (8 and 768 matrices, computed) and at every n = 2^k (Sylvester). |
| `pigeonhole`, `pigeonhole_large_count` | Unconditional, and `MaskLaw` instances exist for every (n, b) (D14). `pigeonhole_large_count` also needs log\|𝓗_n\| ≥ cN_n. For a single n this holds with small enough c > 0 whenever \|𝓗_n\| ≥ 2 and n ≥ 2, so the statement is not vacuous at any fixed n. Whether it holds along an infinite set with fixed c is Blackthorn's open question; the paper does not claim it. |
| `pigeonhole_small_count` | Its hypothesis (determination with probability ≥ p from o(N_n) cells) is, by the theorem itself, at least as strong as a negative answer to Blackthorn's question. That question is open, so the hypothesis is not known to be satisfiable or unsatisfiable. This is the paper's content, not an encoding artefact. No Lean convention makes it trivially true or false. |
| `recovery_of_local`, `prediction_of_local`, `count_iff_predict` | Conditional on `LocalCountBound C`. **LCB C for some C is exactly Thm 1.2 (S9), the L4 target.** No elementary witness exists: the trivial bound log N_H(d) ≤ d log(en²/d) needs C ~ log n · log(en²/d), which is unbounded. So until L4 lands, these theorems rest on the paper's Thm 1.2. That result was confirmed by two reviews, the second from a different model family. Small-case consistency: LCB is not refuted at n = 2 (needs C ≥ 0.36) or at n = 4 (needs C ≥ 1.395, exhaustive over 2^16 centres). It is consistent with Blackthorn's d = n² bound. Within each theorem, the remaining hypotheses (q-range nonempty for n ≥ e^{2C}, b < n², 𝒩 infinite with 𝓗_n ≠ ∅, for example powers of 2) are satisfiable. |

## 4. Suggested Lean changes

### Must-fix

None. No statement says something different from the paper, and none is vacuous by encoding.

### Should-fix (closes the only *weaker* item; recommended before announcing "Theorem 1.1
formalized conditional on 1.2", in line with author adjustment #1)

Add the two missing sampling models of Theorem 1.1. Proposed text, untested because Lean is
not installed here:

```lean
/-- Sets of cells (any size) on which some Hadamard matrix other than `H` agrees with `H`. -/
def badSets {n : ℕ} (H : SignMatrix n) : Finset (Finset (Cell n)) :=
  univ.filter fun M => ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn M H Y

/-- **Theorem 1.1, model 2 (each cell independently with probability `q`)**, conditional on
Theorem 1.2. -/
theorem recovery_bernoulli_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : H ∈ hadamards n) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    ∑ M ∈ badSets H, q ^ M.card * (1 - q) ^ (n ^ 2 - M.card) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) := by
  sorry

/-- **Theorem 1.1, model 3 (`⌈q n²⌉` independent uniform draws with replacement)**,
conditional on Theorem 1.2. There are `(n²)^s` draw sequences. -/
theorem recovery_replacement_of_local {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    {H : SignMatrix n} (hH : H ∈ hadamards n) {q : ℝ} (hq : 2 * C / Real.log n ≤ q)
    (hq1 : q ≤ 1) :
    (((univ : Finset (Fin ⌈q * (n : ℝ) ^ 2⌉₊ → Cell n)).filter fun f =>
        ∃ Y ∈ hadamards n, Y ≠ H ∧ AgreeOn (univ.image f) H Y).card : ℝ) ≤
      (n : ℝ) ^ 2 * Real.exp (-(q * n / 2)) * ((n : ℝ) ^ 2) ^ ⌈q * (n : ℝ) ^ 2⌉₊ := by
  sorry
```

Notes on this text. M.card ≤ n² always holds, so the natural-number subtraction is exact. At
q = 1, Lean's 0^0 = 1 gives the point mass on the full set, which is correct. Optionally, define
`badMasks H s := (badSets H).filter (·.card = s)` so that the three models share one event.

### Cosmetic

1. Split `count_iff_predict` into
   `predict_of_count` (⇒, **no** `hC`) and `count_of_predict (hC : LocalCountBound C)` (⇐),
   and keep the iff as a two-line corollary. This shows that Theorem 1.2 is used only where
   the paper uses it.
2. Add the "Hence" sentence of Prop 1.3 as a corollary: for every `MaskLaw n b` with
   `4 * b ≤ n ^ 2`, every M in its support has distinct Y, Y′ ∈ 𝓗_n agreeing on M. Add the
   "In particular" instance of Thm 1.1 at `q = 2 * C / Real.log n`, with hypothesis
   `2 * C ≤ Real.log n`.
3. Rename the bound variable `𝒩` (U+1D4A9) in `count_iff_predict`. It is a different character
   from the nhds notation `𝓝` (U+1D4DD) used on the same lines; I checked the code points. My
   understanding, from memory and not checked here, is that Lean's `isLetterLike` accepts
   U+1D49C–U+1D59F, so it should parse. The two glyphs are easily confused by readers, so a
   name like `S` or `orders` is clearer.
4. Add `#print axioms LocalCount.local_count` to `LocalCountAudit.lean`. It will show
   `sorryAx` until L4, which makes the dependency visible.
5. The `Nscale` docstring could note that the value is 0 for n ≤ 1 (the x/0 convention) and
   that it is used only for n ≥ 2 or in limits. The `predErr` docstring could note that the
   value is 0 for b ≥ n² (it now says only "meaningful for b < n²").
6. Unused hypotheses (`hF` in `pigeonhole`, `hc` in `pigeonhole_large_count`, `hex` where it is
   implied) are harmless. Keep them for readability.

## 5. Comparison with the module docstring (read after forming the judgements above)

The docstring lists as not formalized: models 2 and 3 of Thm 1.1, Remark 1.7 (noise), and
Thm 1.2 itself. This matches S2a and S9. It does not mention these omissions found above, all
cosmetic:
- the "Hence" sentence of Prop 1.3;
- the "In particular" sentence of Thm 1.1;
- the "optimal up to the constant" sentence of Prop 1.4 (ii);
- that `count_iff_predict` assumes `hC` for both directions.

Remark 1.7 (noise) was outside the requested items and was not audited.

```
FIDELITY
items: 24  equal: 22  weaker: 1  stronger: 1  different: 0
must_fix: 0
verdict: ACCEPT-WITH-CHANGES
```

Verdict rationale. All 15 definitions and 8 of 9 statements are equal to, or benignly stronger
than, the paper. No Lean convention (x/0 = 0, log 0 = 0, ⊥ filters, b ≥ n²) makes any statement
vacuous or trivially true. The single weaker item is `recovery_of_local`, which covers one of
the three sampling models of Thm 1.1 and documents the omission. The changes are recommended
rather than blocking: proving work on the current statements can start.
