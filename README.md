# A Hadamard matrix is determined by a vanishing fraction of its entries

Jeffery Kline

*Private pre-release draft. Items marked [[TBD]] are settled at release.*

**Status: [[TBD: status line, mirroring the predecessor: "version X admitted DATE", tag link, version DOI, all-versions DOI, archive verified]].** The proofs passed process-separated AI reviews; admission is a release decision, not peer review, and independent expert review is [[TBD: pending / done]]. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md) · [[TBD: Hexagon link, if deposited]]

How many of the $n^2$ entries of a Hadamard matrix must one observe to determine it? Write $N=n^2/\log n$. Blackthorn proved that there are at most $\exp(O(N))$ Hadamard matrices of order $n$. We show that this scale also governs recovery. There is an absolute constant $C'$ such that, for every $n\ge e^{C'}$ and every fixed Hadamard matrix of order $n$, observing a uniformly random set of $\lceil C'N\rceil$ of its entries determines it among all Hadamard matrices of order $n$, except with probability at most $n^2e^{-C'n/(2\log n)}$; this tends to $0$ as $n\to\infty$. By the pigeonhole principle, recovering a positive fraction of the Hadamard matrices of every large order from $o(N)$ random entries would improve Blackthorn's bound.

The statement is for each fixed target, and it has to be. For every order $n\ge2$ admitting a Hadamard matrix, no fixed set of at most $n^2/4$ cells distinguishes all Hadamard matrices of order $n$. Yet $O(N)$ adaptively chosen queries identify every one of them with certainty. The adaptive result is general. Suppose that for every codeword of a binary code of length $\ell$, observing each coordinate independently with probability $p$ leaves an expected number of competing codewords at most $1/2$. Then $O(p\ell)$ deterministic adaptive queries identify every codeword. For decision trees of depth $t\ge1$ on $m\ge2$ variables this gives $O(t2^t\log m)$ deterministic adaptive queries, a factor $2^t$ below Bshouty's deterministic bound $O(t4^t\log m)$.

The recovery results follow from a local counting theorem: for $n\ge2$, every Hamming ball of radius $d$ with $n\le d\le n^2$ about an $n\times n$ sign matrix contains at most $\exp(O(d/\log n))$ Hadamard matrices. The proof combines Blackthorn's determinant-potential method with an entropy argument for sums of sparse integer vectors. Prediction, a much weaker task than recovery, is equivalent to counting. Along any infinite set of orders $n$ at which Hadamard matrices exist, there are $\exp(o(N))$ of them exactly when $o(N)$ random entries of a Hadamard matrix of order $n$, chosen uniformly at random, suffice to predict a random unseen entry with error probability tending to zero.

## What is new

[[TBD: the author to approve this section; it restates the paper's own claims in plain words and must be re-checked against the final paper and the prior-art rescan.]]

Before this paper, the best known upper bound on the number of Hadamard matrices of order $n$ was Blackthorn's $\exp(O(n^2/\log n))$, which improved the earlier $2^{(1/2-c)n^2}$ of Ferber, Jain and Zhao. We are not aware of an earlier count of the Hadamard matrices near a given sign matrix, or of a recovery statement from $o(n^2)$ random entries. The paper contributes the following.

- **Local count (Theorem 1.2).** There is an absolute constant $C$ such that for every $n\ge2$, every $n\times n$ sign matrix $H$ and every $d$ with $n\le d\le n^2$, at most $\exp(Cd/\log n)$ Hadamard matrices of order $n$ differ from $H$ in at most $d$ entries (the logarithm of $\max(1,\cdot)$ of the count is at most $Cd/\log n$). At $d=n^2$ this is Blackthorn's bound. The center $H$ need not be orthogonal.
- **Recovery from random entries (Theorem 1.1).** The statement above, for a uniformly random set of cells, for each cell kept independently with probability $q$, or for independent draws with replacement, with $q\ge C'/\log n$. The bound on the failure probability is $n^2e^{-qn/2}$. The proof gives no efficient decoder.
- **Fixed cells cannot work for all targets (Proposition 1.3).** At every order $n\ge2$ admitting a Hadamard matrix, for every set of at most $n^2/4$ cells there are two Hadamard matrices that agree on it and differ in exactly $n$ entries.
- **Adaptive identification (Theorem 1.9, Corollary 1.10).** The code statement above, and the Hadamard case: $O(N)$ adaptive queries identify every Hadamard matrix of order $n$ with certainty.
- **Decision trees (Lemma 7.4, Corollary 7.5).** For $t\ge1$ and $m\ge2$, $O(t2^t\log m)$ deterministic adaptive membership queries identify every function computed by a decision tree of depth $t$ on $m$ variables. For $1\le t\le m/2$ this is within a factor $O(t)$ of the lower bound $\Omega(2^t\log m)$. The same number of queries was known, even nonadaptively, for functions of at most $t$ variables (Bshouty and Costa). For adaptive strategies this is a factor $2^t$ below Bshouty's deterministic bound $O(t4^t\log m)$ (Theorem 8 of his survey). Bshouty and Haddad-Zaknoon give polynomial-time algorithms using $2^{5.83t}+2^{2t+o(t)}\log m$ queries (deterministic) and $\tilde O(4^t)+2^t\log m$ (randomized); ours is the smaller bound when $\log m$ is small compared with $2^t/t$.
- **Counting and prediction are equivalent at scale $N$ (Corollaries 1.5 and 1.6).** The last claim of the abstract.

[[TBD: confirm theorem numbers against the frozen paper; they match the compiled draft of 19 December 2026 and may shift.]]

The following are not new. The lattice inputs are Blackthorn's, and rest on Letwin, Reis and Rothvoss, on Stuhler, on Regev and Stephens-Davidowitz, and on Banaszczyk. Entropy inequalities for sums are classical in additive combinatorics. The paper says explicitly which step of Blackthorn's Theorem 3.1 it applies to arbitrary rational subspaces (Lemma 2.7, checked by reconstruction and not covered by Blackthorn's Lean files).

These statements are bounded by the sources we searched. [[TBD: link the prior-work record, if it is released.]]

## Earlier work

Blackthorn proved the upper bound $\exp(O(n^2/\log n))$ on the number of Hadamard matrices of order $n$; his preprint is not refereed and its hosting record describes the text as primarily AI-generated and not checked by a human. The paper relies on Blackthorn's lattice results and determinant-potential method, and on his Lean formalization of Sections 2 to 5, which we have not replayed. Bshouty's survey of exact learning from membership queries gives the earlier deterministic decision-tree bound $O(t4^t\log m)$, and credits a general bound to Hegedűs and Moshkov. [[TBD: the paper's bibliography has no separate entry for Hegedűs or Moshkov; it cites them only through Bshouty (Lemma 3). Decide whether to add entries.]] [[TBD: cite also Ferber–Jain–Zhao, Stepaniants, Ó Catháin–Wanless, Bshouty–Haddad-Zaknoon and the author's earlier paper, as the paper does; links below to be re-checked at freeze.]]

[Blackthorn, preprint (December 2026)](https://hexagonmath.org/pdf/2612.00850v1) · [Blackthorn, Lean 4 proofs, version 1.1.0](https://doi.org/10.5281/zenodo.24952985) · [Bshouty (2017)](https://arxiv.org/abs/1706.03935) · [Bshouty and Haddad-Zaknoon (2019)](https://arxiv.org/abs/1901.07750) · [Ferber, Jain and Zhao (2022)](https://doi.org/10.1017/S0963548321000377) · [Letwin, Reis and Rothvoss (2026)](https://arxiv.org/abs/2610.29238v2) · [Regev and Stephens-Davidowitz (2024)](https://doi.org/10.4007/annals.2024.199.1.1) · [Ó Catháin and Wanless (2015)](https://arxiv.org/abs/1502.02353) · [Kline (2019)](https://doi.org/10.1016/j.tcs.2019.01.025)

## Paper and verification

[Read the paper](paper/main.pdf) or [inspect the TeX source](paper/main.tex).
- Section 1 states the results and credits earlier work. Section 2 collects the lattice facts.
- Section 3 proves the one-level inequality, Section 4 the row bound, and Section 5 deduces the local count.
- Section 6 proves the recovery, counting and prediction results, and Section 7 the adaptive theorem and its decision-tree application.

[[TBD: section numbers above follow the draft's organization paragraph; verify against the final paper.]]

| Claim | Status |
|---|---|
| Theorems 1.1 and 1.2, and the results that depend on them | proved on paper; checked by process-separated AI reviews and by an examination from a second model family; independent human expert review [[TBD]] |
| Theorem 1.9, Lemma 7.4, Corollary 7.5, Proposition 1.3 | proved on paper; formalized in Lean 4 [[TBD: final scope]] |
| Theorem 1.2 | [[TBD: formalized / formalized conditional on `LatticeFacts` / not formalized]] |

A Lean 4 formalization on [[TBD: path in the release repository, e.g. `lean/`]] checks the following. [[TBD: final scope; drafting-time facts only.]]
- Theorem 1.9 (adaptive identification), with the least distance allowed to be any positive integer lower bound, and with a formal constant; Lemma 7.4 and Corollary 7.5 (decision trees), with a constant that does not depend on $m$ or $t$; Proposition 1.3, in full. Each uses only Lean's standard axioms and depends on no unproved statement.
- Proposition 1.4 (pigeonhole), apart from its last sentence, which uses Theorem 1.1.
- Theorem 1.1 and Corollaries 1.5, 1.6, 1.7 and 1.10 in versions that take Theorem 1.2 as a hypothesis.
- Theorem 1.2 is not formalized as of this draft. The one-level inequality is under way relative to a structure `LatticeFacts` of lattice inputs; see [VERIFICATION.md](VERIFICATION.md) for the disclosures.

Run `make lean` (needs `elan`; downloads the Mathlib cache), or see the CI run named in [VERIFICATION.md](VERIFICATION.md).

No result depends on a numerical computation.

Jeffery Kline directed the work and used AI in deriving, checking and writing it. No independent human expert has examined the proofs. [[TBD: the author to confirm this sentence and the paper's Role of AI paragraph.]]

## Citation

Jeffery Kline, *A Hadamard matrix is determined by a vanishing fraction of its entries*, version [[TBD]], [doi:[[TBD]]](https://doi.org/[[TBD]]). All versions: [doi:[[TBD]]](https://doi.org/[[TBD]]). See the [citation metadata](CITATION.cff).

The paper and code are available under GPL-3.0-only. [[TBD: the predecessor also licenses paper/main.tex and main.pdf under CC BY 4.0; confirm the same here.]] [License](LICENSE) · [Citation metadata](CITATION.cff)
