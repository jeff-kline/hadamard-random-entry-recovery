# Statement packet (Stage 1): adaptive identification

Refrozen 19 Dec 2026 at manuscript commit 9c336ac.

Read this file first, and attack the statements before opening the manuscript's proof (Section 7 of
frozen/main.tex).

## Definitions
- A **binary code** of length ℓ is a set X ⊆ {±1}^ℓ with |X| ≥ 2.
- d(x, y) is the Hamming distance; D(x, y) ⊆ [ℓ] is the set of coordinates where x and y differ.
- Δ is the least distance between distinct codewords.
- A **deterministic adaptive strategy** queries coordinates of an unknown x ∈ X in rounds. Each round is a set of
  coordinates chosen from the answers to earlier rounds. When it stops, the strategy names x.
- The **cost** of a strategy is the largest number of queries over x ∈ X.
- 𝓗_n is the set of Hadamard matrices of order n. Each is a ±1 matrix H with H Hᵀ = nI, viewed as a code of
  length n² whose coordinates are the cells. Distinct members of 𝓗_n differ in at least n cells.
- **Theorem 1.2** (local count; assume it here): there is an absolute constant C such that for n ≥ 2, every
  Hamming ball of radius d, with n ≤ d ≤ n², about an n × n sign matrix contains at most exp(Cd/log n) members
  of 𝓗_n.

## Theorem 1.9 (adaptive identification)
There is an absolute constant K with the following property. Let X be a binary code of length ℓ, and let
0 < p ≤ 1 satisfy

  Σ_{y ∈ X, y ≠ x} (1 − p)^{d(x,y)} ≤ 1/2  for every x ∈ X.   (2)

Then a deterministic adaptive strategy of cost at most Kpℓ identifies every codeword, in at most (h + 1)²
rounds, where h = 1 + ⌊log₂(ℓ/Δ)⌋.

## Corollary 1.10
There is an absolute constant K′ such that for every n ≥ 2 with 𝓗_n ≠ ∅, a deterministic adaptive strategy
identifies every member of 𝓗_n with at most K′n²/log n entry queries, in O(log² n) rounds.

## Abstract sentences to check against the body (current abstract, second paragraph, verbatim)
- "At every order $n\ge2$ admitting a Hadamard matrix, any fixed set of cells that distinguishes all Hadamard
  matrices of order $n$ has more than $n^2/4$ cells, yet $O(N)$ adaptive queries identify every one of them with
  certainty." Here N = n²/log n.
- "More generally, suppose that for every codeword of a binary code of length $\ell$, observing each coordinate
  independently with probability $p$ leaves an expected number of competing codewords at most $1/2$. Then
  $O(p\ell)$ deterministic adaptive queries identify every codeword."
- "For example, $O(t2^t\log m)$ such queries identify every function computed by a decision tree of depth $t$ on
  $m$ variables, improving the previous deterministic bound $O(t4^t\log m)$."

## Context for priority (verify; do not assume)
The general bound OPT ≤ (ETD/log₂ETD)·log₂|X| + ETD, in terms of the extended teaching dimension ETD, is
credited to Hegedűs and Moshkov (Bshouty's survey, arXiv:1706.03935, Lemma 3; a copy is in frozen/). The
manuscript claims that under (2) it gives only O((pℓ)²/log(2 + pℓ)), and that no earlier bound of order pℓ is
known to the authors.

## Corollary 7.5 (decision trees; added after the first freeze)
Let DT_t(m) be the set of Boolean functions on {0,1}^m computed by decision trees of depth at most t, viewed as
truth tables (a code of length 2^m; a coordinate query is a membership query). For m, t ≥ 1 a deterministic
adaptive strategy identifies every f ∈ DT_t(m) with at most min{2^m, 2^{t+1}K(t log(6m) + log 4)} membership
queries in at most (t+2)² rounds; in particular O(t2^t log m). The manuscript compares this with Bshouty's
Ω(2^t log m) ≤ OPT_AD ≤ OPT_NAD ≤ O(t4^t log m) (arXiv:1706.03935, Theorem 8, Problem 6.1).
