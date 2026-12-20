# r4-adaptive, Stage 1: isolated failure search (statements only)

Exposure: `audit/r4-adaptive/packet-statement.md` only (plus a grep of `paper/main.tex`, which
does not contain the adaptive section). `proof.md`, other audit files not opened.

## 1. Structural checks

**(267) forces log|C| ≤ Mλ + log 2 (so the information bound never beats O(Mλ)).**
Let p = 1 − e^{−λ} and S a Bernoulli(p) subset of [M]. P(x,y agree on S) = (1−p)^{d(x,y)} = e^{−λd(x,y)}.
By (267) and Markov, for each x, P(S identifies x within C) ≥ 1/2. For fixed S at most 2^{|S|}
codewords are identified (distinct restrictions). Hence |C|/2 ≤ Σ_x P(S identifies x) ≤ E 2^{|S|}
= (1+p)^M ≤ e^{pM} ≤ e^{λM}. So log|C| ≤ λM + log 2. No contradiction with the lower bound
cost ≥ log₂|C|.

**Extended teaching dimension is O(λM).** For any z ∈ {0,1}^M (codeword or not) let x be a nearest
codeword; for y ≠ x, d(x,y) ≤ 2d(z,y), so Σ_{y≠x} e^{−2λ d(z,y)} ≤ 1/2. A Bernoulli(1−e^{−2λ}) set
then leaves, in expectation, at most 1/2 rivals of x agreeing with z; so every z has a specifying set
of size ≤ 2λM + O(1). The adversary (ETD) lower bound therefore also never exceeds O(λM). Combined
with Hegedűs' generic bound this alone gives only O((λM)²/log(λM)); Claim B needs more than generic
teaching-dimension theory, so it is a genuinely structural claim, not a corollary of known bounds.

**Non-vacuity.** (267) holds with Mλ = o(M): e.g. the length-M Hadamard (first-order Reed–Muller)
code with 2M words, distances M/2 and M, satisfies (267) at λ = 2 log(4M)/M, so Mλ = O(log M).
For Hadamard matrices it holds with λ = (C+1)/log n conditional on Theorem LC (below).

**λΔ ≥ log 2 and h² = O(Mλ).** Closest pair gives e^{−λΔ} ≤ 1/2. Then h ≤ 1 + log₂(Mλ/log 2) and
Mλ ≥ log 2, so h² = O(Mλ). Since (263) implies (267) (h ≥ 1), Claim B implies Claim A.

**Degenerate codes.** |C| = 2, Δ = M: λ* = log2/M, Mλ* = log 2, cost 1 — fine with an absolute
constant ≥ 1/log 2 (cost ≥ 1 and Mλ ≥ log 2 always). |C| = 2, Δ = 1: Mλ* = M log 2, cost 1.
Repetition/product codes C₀^m: (267) forces λ ≈ log(2.5m)/M₀ for repetition blocks, Mλ ≈ m log m
against cost m; product structure inflates λ, it does not defeat the bound.

**Claim C λ computation.** With N_x(d) the cumulative count (≥ exact count at distance d, includes x),
Σ_{y≠x} e^{−λd(x,y)} ≤ Σ_{d=n}^{n²} N_x(d) e^{−λd} ≤ Σ_{d=n}^{n²} e^{(C−(C+1))d/log n}
≤ n² e^{−n/log n}, using Lemma D for d ≥ n and LC for n ≤ d ≤ n². Correct. For large n this is
≤ 1/(2h) with h = 1 + ⌊log₂ n⌋, so (263) and (267) hold; Mλ = (C+1)n²/log n. The "O(log² n)
successive batches" part is not a consequence of Claim A/B as stated (which say nothing about
rounds); it must come from the proof's structure. Flagged for Stage 2.

**Claim D.** P(x,y agree on a Bernoulli(p) set) = (1−p)^{d} = e^{−λd} with λ = −log(1−p), exactly.
So the hypothesis is literally (267) and the conclusion is Claim B at cost O(−M log(1−p)), which is
O(pM) when p ≤ 1 − c (in particular for "vanishing" p). For p → 1 the phrase "same order" would
fail (−log(1−p) ≫ p), but the remark says "vanishing", so no defect. Claim D is exactly as strong as
Claim B, nothing more.

**Quantifier drift.** (267) is a max over x (worst case), and the claimed cost is worst case over x.
No average-vs-worst drift is visible in the statements. Prop AT (non-adaptive needs > n²/4) is
compatible with Claim C: adaptivity is essential.

## 2. Brute force: exact min adaptive depth vs M·λ*

Script (scratch, not in repo): exact minimax decision-tree depth by memoized recursion over the
consistent family; λ* by bisection on max_x Σ_{y≠x} e^{−λd}. One core, < 10 CPU-s total.

| family | M | |C| | depth | M·λ* | depth/(Mλ*) |
|---|---|---|---|---|---|
| random codes, M ∈ {6..12}, |C| ≤ 16, 400 samples | — | — | — | — | max 0.866 |
| hill-climb maximizing ratio, M ∈ {8..14}, |C| ≤ 10 | — | — | — | — | max 0.812 |
| star: centre + k disjoint arms of weight w, k ≤ 8 | ≤ 24 | k+1 | k | 2.77..22.2 | 0.72 → 0.36 (decreasing in k) |
| {0} ∪ unit vectors | 16 | 17 | 16 | 55.5 | 0.29 |

No code reached ratio 1; the structured families have ratio decreasing in size. Tiny codes cannot
show asymptotic growth, so this is weak evidence only.

## 3. Attempted asymptotic separations (reasoned, not computed)

Families examined for min-depth/(Mλ*) → ∞:
- stars with disjoint arms; nested stars at two scales; constant-weight codes with r-regular supports
  (adversary answering 0 forces ≥ (N−1)/r queries; (267) forces Mλ ≳ N log(2N)/(2r));
- codes with all pairwise distances ≥ cM (greedy coordinate splitting gives depth O(log|C|/c), and
  Mλ ≥ 2 log|C|·(1/2)/... so ratio bounded);
- product codes (λ inflated by log m).
In each, the natural adversary lower bound sits a log factor below Mλ*. I found no family where
adaptive depth exceeds O(Mλ*). I did not derive Claim B myself: the obstacle is that after a round
of sampling the consistent family can have small diameter but a large set of active coordinates,
and a generic halving argument then loses a factor log|C| (Hegedűs-type). Whatever the proof does,
it must control the size of the active coordinate set, not only the diameter.

## 4. Questions carried into Stage 2
1. How is the active-coordinate set kept at O(diameter) deterministically (this is where a log factor
   would be lost)?
2. Where does the "O(log² n) batches" claim in Claim C come from?
3. Is the absolute constant genuinely absolute (no dependence on h hidden in Claim B)?

```
STAGE: INITIAL
VERDICT: NOT-BROKEN
EVIDENCE: (267) implies log|C| ≤ Mλ+log2 and ETD ≤ 2λM+O(1), so neither standard lower bound refutes Claim B; Claim C's λ computation checked exactly; Claim D's hypothesis is literally (267); brute force on ~430 small codes and hill-climbing gave max depth/(Mλ*) = 0.866; structured families (stars, units+0) have decreasing ratio.
COVERAGE: Claims A-D statements; degenerate codes; cost accounting; non-vacuity; Claim C λ; Claim D implication. Not covered: an independent proof of Claim B (not derived); asymptotic search beyond hand-analysed families; the batch-count assertion in Claim C (not implied by A/B as stated).
DEPENDENCIES: Theorem LC and Lemma D taken as given for Claim C.
EXPOSURE: packet-statement.md (+ grep of paper/main.tex, which lacks the section); Python brute force in a venv.
RESOURCES: < 10 CPU-seconds, one core, codes with M ≤ 24 and |C| ≤ 17.
```
