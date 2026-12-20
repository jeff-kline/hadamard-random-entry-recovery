# A Hadamard matrix is determined by a vanishing fraction of its entries

Jeffery Kline

*Private pre-release draft. Items marked [[TBD]] are settled at release.*

**Status: [[TBD: status line, mirroring the predecessor: "version X admitted DATE", tag link, version DOI, all-versions DOI, archive verified]].** The proofs passed process-separated AI reviews; admission is a release decision, not peer review, and independent expert review is [[TBD: pending / done]]. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md) · [[TBD: Hexagon link, if deposited]]

A Hadamard matrix is determined by a vanishing fraction of its entries. Write $N=n^2/\log n$. For each fixed Hadamard matrix of order $n$, a uniformly random set of $O(N)$ entries determines it among all Hadamard matrices of order $n$ with probability tending to one. This matches the scale of Blackthorn's upper bound $\exp(O(N))$ on their number. By the pigeonhole principle, recovering a positive fraction of the Hadamard matrices of every large order from $o(N)$ random entries would improve that bound.

At every order $n\ge2$ admitting a Hadamard matrix, any fixed set of cells that distinguishes all Hadamard matrices of order $n$ has more than $n^2/4$ cells, yet $O(N)$ adaptive queries identify every one of them with certainty. More generally, suppose that for every codeword of a binary code of length $\ell$, observing each coordinate independently with probability $p$ leaves an expected number of competing codewords at most $1/2$. Then $O(p\ell)$ deterministic adaptive queries identify every codeword. For example, for $t\ge1$ and $m\ge2$, $O(t2^t\log m)$ such queries identify every function computed by a decision tree of depth $t$ on $m$ variables, improving Bshouty's bound $O(t4^t\log m)$.

The recovery results follow from a local counting theorem: for $n\ge2$, every Hamming ball of radius $d$ with $n\le d\le n^2$ about an $n\times n$ sign matrix contains at most $\exp(O(d/\log n))$ Hadamard matrices. The proof combines Blackthorn's determinant-potential method with an entropy argument for sums of sparse integer vectors.

Prediction, a much weaker task than recovery, is equivalent to counting. Along any infinite set of orders $n$ at which Hadamard matrices exist, there are $\exp(o(N))$ of them exactly when $o(N)$ random entries of a Hadamard matrix of order $n$, chosen uniformly at random, suffice to predict a random unseen entry with error probability tending to zero.

## What is new

[[TBD: the author to approve this section; it restates the paper's own claims in plain words and must be re-checked against the final paper and the prior-art rescan.]]

Before this paper, the best known upper bound on the number of Hadamard matrices of order $n$ was Blackthorn's $\exp(O(n^2/\log n))$, which improved the earlier $2^{(1/2-c)n^2}$ of Ferber, Jain and Zhao. We are not aware of an earlier count of the Hadamard matrices near a given sign matrix, or of a recovery statement from $o(n^2)$ random entries. The paper contributes the following.

- **Local count (Theorem 1.2).** There is an absolute constant $C$ such that for every $n\ge2$, every $n\times n$ sign matrix $H$ and every $d$ with $n\le d\le n^2$, at most $\exp(Cd/\log n)$ Hadamard matrices of order $n$ differ from $H$ in at most $d$ entries (the logarithm of $\max(1,\cdot)$ of the count is at most $Cd/\log n$). At $d=n^2$ this is Blackthorn's bound. The center $H$ need not be orthogonal.
- **Recovery from random entries (Theorem 1.1).** There is an absolute constant $C'$ such that for $n\ge2$, every fixed Hadamard matrix of order $n$ and $q\in[C'/\log n,1]$, its entries in a random set of cells determine it among all Hadamard matrices of order $n$, except with probability at most $n^2e^{-qn/2}$. The cells may be a uniformly random set of $\lceil qn^2\rceil$ cells, each cell kept independently with probability $q$, or $\lceil qn^2\rceil$ independent uniform draws with replacement. For $n\ge e^{C'}$, $\lceil C'N\rceil$ uniformly random entries suffice. The proof gives no efficient decoder.
- **Fixed cells cannot work for all targets (Proposition 1.3).** At every order $n\ge2$ admitting a Hadamard matrix, for every set of at most $n^2/4$ cells there are two Hadamard matrices that agree on it and differ in exactly $n$ entries.
- **Adaptive identification (Theorem 1.9, Corollary 1.10).** The code statement above, and the Hadamard case: $O(N)$ adaptive queries identify every Hadamard matrix of order $n$ with certainty.
- **Decision trees (Lemma 7.4, Corollary 7.5).** For $t\ge1$ and $m\ge2$, $O(t2^t\log m)$ deterministic adaptive membership queries identify every function computed by a decision tree of depth $t$ on $m$ variables. For $1\le t\le m/2$ this is within a factor $O(t)$ of the lower bound $\Omega(2^t\log m)$. The same number of queries was known, even nonadaptively, for functions of at most $t$ variables (Bshouty and Costa). For adaptive strategies this is a factor $2^t$ below Bshouty's deterministic bound $O(t4^t\log m)$ (Theorem 8 of his survey). Bshouty and Haddad-Zaknoon give polynomial-time algorithms using $2^{5.83t}+2^{2t+o(t)}\log m$ queries (deterministic) and $\tilde O(4^t)+2^t\log m$ (randomized); ours is the smaller bound when $\log m$ is small compared with $2^t/t$.
- **Counting and prediction are equivalent at scale $N$ (Corollaries 1.5 and 1.6).** The last claim of the abstract.

The following are not new. The lattice inputs are Blackthorn's, and rest on Letwin, Reis and Rothvoss, on Stuhler, on Regev and Stephens-Davidowitz, and on Banaszczyk. Entropy inequalities for sums are classical in additive combinatorics. The paper says explicitly which step of Blackthorn's Theorem 3.1 it applies to arbitrary rational subspaces (Lemma 2.7, checked by reconstruction).

These statements are bounded by the sources we searched. [[TBD: link the prior-work record, if it is released.]]

## Earlier work

Blackthorn proved the upper bound $\exp(O(n^2/\log n))$ on the number of Hadamard matrices of order $n$; his preprint is not refereed and its hosting record describes the text as primarily AI-generated and not checked by a human. The paper relies on Blackthorn's lattice results and determinant-potential method, and on his Lean formalization of Sections 2 to 5, which we have not replayed. Bshouty's survey of exact learning from membership queries gives the earlier deterministic decision-tree bound $O(t4^t\log m)$, and credits a general bound to Hegedűs and Moshkov. [[TBD: the paper's bibliography has no separate entry for Hegedűs or Moshkov; it cites them only through Bshouty (Lemma 3). Decide whether to add entries.]] [[TBD: cite also Ferber–Jain–Zhao, Stepaniants, Ó Catháin–Wanless, Bshouty–Haddad-Zaknoon and the author's earlier paper, as the paper does; links below to be re-checked at freeze.]]

[Blackthorn, preprint (December 2026)](https://hexagonmath.org/pdf/2612.00850v1) · [Blackthorn, Lean 4 proofs, version 1.1.0](https://doi.org/10.5281/zenodo.24952985) · [Bshouty (2017)](https://arxiv.org/abs/1706.03935) · [Bshouty and Haddad-Zaknoon (2019)](https://arxiv.org/abs/1901.07750) · [Ferber, Jain and Zhao (2022)](https://doi.org/10.1017/S0963548321000377) · [Letwin, Reis and Rothvoss (2026)](https://arxiv.org/abs/2610.29238v2) · [Regev and Stephens-Davidowitz (2024)](https://doi.org/10.4007/annals.2024.199.1.1) · [Ó Catháin and Wanless (2015)](https://arxiv.org/abs/1502.02353) · [Kline (2019)](https://doi.org/10.1016/j.tcs.2019.01.025)

## Paper and verification

[Read the paper](paper/main.pdf) or [inspect the TeX source](paper/main.tex).
- Section 1 states the results and credits earlier work. Section 2 collects the lattice facts.
- Section 3 proves the one-level inequality, Section 4 the row bound, and Section 5 deduces the local count.
- Section 6 proves the recovery, counting and prediction results, and Section 7 the adaptive theorem and its decision-tree application.

| Claim | Status |
|---|---|
| Theorems 1.1 and 1.2, and the results that depend on them | proved on paper; checked by process-separated AI reviews and by an examination from a second model family; independent human expert review [[TBD]] |
| Theorem 1.9, Lemma 7.4, Corollary 7.5, Propositions 1.3 and 5.2 | proved on paper; formalized in Lean 4 in full |
| Theorem 1.2 | proved on paper without conditions; formalized in Lean 4 conditional on five lattice facts that Lean takes as hypotheses |

The directory [`lean/`](lean/) holds a Lean 4 formalization with Mathlib. It contains no `sorry`, and every formal proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [CI workflow](.github/workflows/lean.yml) checks both on every change to the formalization.
- **In full.** Theorem 1.9, with the least distance allowed to be any positive integer lower bound (the formal constant is $K=1188$); Lemma 7.4 and Corollary 7.5, with a constant that does not depend on $m$ or $t$; Proposition 5.2, with a counting form of Chernoff's bound in place of Bernstein's inequality; Proposition 1.3; and Proposition 1.4 apart from its last sentence, which uses Theorem 1.1.
- **Theorem 1.2: unconditional on paper, conditional in Lean.** The paper proves Theorem 1.2 without conditions. Lean proves `local_count_of_inputs`: five lattice facts imply the statement of Theorem 1.2. Lean takes the five facts as hypotheses and does not prove them:
  1. three properties of the determinant $H(V)$ of the lattice $V\cap\mathbb Z^m$ of a rational subspace $V$: $H\ge1$, $H=1$ on coordinate subspaces, and Stuhler's inequality $H(V\cap W)H(V+W)\le H(V)H(W)$;
  2. the volume identity for the projection of $V\cap\mathbb Z^m$ along a subspace $T\le V$;
  3. the volume identity for its dual;
  4. the lattice-point bound of Lemma 2.2;
  5. the short-vector catalogue bound from Step 3 of the proof of Blackthorn's Theorem 3.1.

  Facts 4 and 5 follow from results that Blackthorn proves in Lean; we have not connected the two formalizations. A separate AI review, not machine-checked, found that the true heights of integer lattices satisfy all five facts as stated in Lean, given Stuhler's inequality, the classical volume identities and Blackthorn's Lean results. Lean also records the unconditional statement as the proposition `LocalCountStatement`, without proof, for future integration.
- **Consequences.** Theorem 1.1 and Corollaries 1.5, 1.6, 1.7 and 1.10 are formalized with Theorem 1.2 as a hypothesis, so with the conditional theorem they hold under the same five facts.
- **Changes of route.** Lemma 5.1 is proved without projections, by Parseval's identity and Cauchy–Schwarz. The coordinate step in Lemma 2.9 comes from Stuhler's inequality. The entropy inequalities are used in finite form. In the proof of Lemma 3.2 a pointwise AM–GM bound replaces a use of Cauchy–Schwarz. Theorem 4.1 uses a shorter dyadic schedule of stages. Section 5 splits at $d=n^2/\log^6 n$ rather than $n^2/\log^4 n$ and uses a recursion over decreasing sums.
- **Planned for version 1.1.** Connect this formalization to Blackthorn's, so that the five facts are proved in Lean rather than assumed.

To build locally (needs `elan`; downloads the Mathlib cache): `cd lean && lake exe cache get && lake build LocalCount`. Then `lake env lean LocalCountAudit.lean` prints the axioms of every audited declaration.

No result depends on a numerical computation.

Jeffery Kline directed the work and used AI in deriving, checking and writing it. No independent human expert has examined the proofs. [[TBD: the author to confirm this sentence and the paper's Role of AI paragraph.]]

## Citation

Jeffery Kline, *A Hadamard matrix is determined by a vanishing fraction of its entries*, version [[TBD]], [doi:[[TBD]]](https://doi.org/[[TBD]]). All versions: [doi:[[TBD]]](https://doi.org/[[TBD]]). See the [citation metadata](CITATION.cff).

The paper and code are available under GPL-3.0-only. [[TBD: the predecessor also licenses paper/main.tex and main.pdf under CC BY 4.0; confirm the same here.]] [License](LICENSE) · [Citation metadata](CITATION.cff)
