# Stage 1 packet: adaptive deterministic identification (statements only)

Natural logarithms throughout. No proof is included in this packet.

## Setting

A *binary code* is a set C ⊆ {0,1}^M (or {±1}^M) with |C| ≥ 2. d(x,y) is Hamming distance;
Δ = min distance of C, Δ ≥ 1. A *coordinate query* asks for x_i at one coordinate i of the unknown
codeword x ∈ C. A *deterministic adaptive identification strategy* is a decision tree: each internal node
names a coordinate (or a batch of coordinates, counted with multiplicity as separate queries), the
branches are the answers, and each leaf names a single codeword consistent with all answers on its path.
Its *cost* is the maximum number of queries along any root-to-leaf path (worst case over x ∈ C).
Zero error for every x ∈ C is required. No efficiency of computing the tree is claimed.

## Claims under examination

**Claim A (general form with h).** Let h = 1 + ⌊log₂(M/Δ)⌋. If for some λ > 0
    max_{x ∈ C} Σ_{y ∈ C, y ≠ x} e^{−λ d(x,y)} ≤ 1/(2h),                                  (263)
then there is a deterministic adaptive identification strategy of cost O(Mλ + h²), with an absolute
implied constant.

**Claim B (stronger general form).** If for some λ > 0
    max_{x ∈ C} Σ_{y ≠ x} e^{−λ d(x,y)} ≤ 1/2,                                              (267)
then there is a deterministic adaptive identification strategy of cost O(Mλ), absolute constant.
(The author notes (267) gives λΔ ≥ log 2 by taking a closest pair, so h² = O(Mλ).)

**Claim C (Hadamard application, conditional on Theorem LC below).** For n×n Hadamard matrices
(entries ±1, H Hᵀ = nI), viewed as a code of length M = n² with Δ = n (Lemma D), there is a deterministic
decision tree that identifies every Hadamard matrix of order n with O(n²/log n) entry queries on every
branch, in O(log² n) successive batches. The author takes λ = (C+1)/log n with C the constant of
Theorem LC, claims Σ_{y≠x} e^{−λ d(x,y)} ≤ n² exp(−n/log n) for Hadamard x, hence (263)/(267) for large n;
bounded orders are queried in full.

**Claim D (side remark).** "Thus a vanishing union-bound sampling rate for individual targets automatically
gives a deterministic adaptive scheme of the same order with zero error for every target." In particular
(267) holds with λ = −log(1−p) whenever, for every target x, the expected number of rivals y ≠ x that agree
with x on an independent Bernoulli(p) set of coordinates is at most 1/2.

## Inputs from the paper (take as given; they are proved elsewhere)

**Theorem LC (local count).** There is an absolute constant C such that for every n ≥ 2, every n×n sign
matrix H and every d with n ≤ d ≤ n²,
    log max(1, N_H(d)) ≤ C d / log n,   N_H(d) = #{Y Hadamard of order n : d(Y,H) ≤ d}.

**Lemma D (distance).** Distinct Hadamard matrices of order n differ in at least n entries; negating one
row attains n.

**Proposition AT (all targets at once).** For every set of at most n²/4 cells there are distinct Hadamard
matrices of order n agreeing on it; so no fixed (non-adaptive) set of ≤ n²/4 cells determines every
Hadamard matrix of order n.

## Contrast the author draws

Non-adaptive: a fixed cell set that identifies all targets needs > n²/4 cells (Prop AT); random
O(n²/log n) cells identify each fixed target with probability 1 − n²e^{−Ω(n/log n)}. Claim C says adaptivity
gives O(n²/log n) deterministically for every target. Known lower bound for any tree: cost ≥ log₂|C|.

## Author's own sanity example (may use)

For a fixed Hadamard H, the family {H} ∪ {H with row i negated : i = 1..n}: every cell has minority exactly
one, and exact identification inside this family can need n queries though log of its size is log(n+1).
The author says this disproves a universal constant-fraction balanced-split lemma.
