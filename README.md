# A Hadamard matrix is determined by a vanishing fraction of its entries

Jeffery Kline

**Status: version 1.1.0 admitted 2026-12-20.** Tag [`v1.1.0`](https://github.com/jeff-kline/hadamard-random-entry-recovery/releases/tag/v1.1.0), version DOI [10.5281/zenodo.25452098](https://doi.org/10.5281/zenodo.25452098), all versions [10.5281/zenodo.25435807](https://doi.org/10.5281/zenodo.25435807). The archive has been verified. Version 1.0.0 (admitted 2026-12-19): [10.5281/zenodo.25435808](https://doi.org/10.5281/zenodo.25435808). The proofs passed process-separated AI reviews; no independent human expert has examined them. Admission is a release decision, not peer review. [Read the paper (PDF)](paper/main.pdf) · [Release record](ADMISSION.md) · Also on [Hexagon](https://hexagonmath.org/abs/2612.04862).

**New in version 1.1.** Theorem 1.2 and its main consequences are now formally verified in Lean 4 with no assumed lattice facts: version 1.1 proves the five lattice facts that version 1.0 took as hypotheses. No mathematical statement changed.

A Hadamard matrix is determined by a vanishing fraction of its entries. Write $N=n^2/\log n$. For each fixed Hadamard matrix of order $n$, a uniformly random set of $O(N)$ entries determines it among all Hadamard matrices of order $n$ with probability tending to one. This matches the scale of Blackthorn's upper bound $\exp(O(N))$ on their number. By the pigeonhole principle, recovering a positive fraction of the Hadamard matrices of every large order from $o(N)$ random entries would improve that bound.

The recovery results follow from a local counting theorem: for $n\ge2$, every Hamming ball of radius $d$ with $n\le d\le n^2$ about an $n\times n$ sign matrix contains at most $\exp(O(d/\log n))$ Hadamard matrices. The proof combines Blackthorn's determinant-potential method with an entropy argument for sums of sparse integer vectors.

Predicting a single unseen entry characterizes when Blackthorn's bound can be improved. Choose a Hadamard matrix of order $n$ uniformly at random. Along any infinite set of orders at which such matrices exist, their number is $\exp(o(N))$ exactly when revealing its entries in $o(N)$ uniformly chosen cells suffices to predict a random unseen entry with error probability tending to zero.

At every order $n\ge2$ admitting a Hadamard matrix, any fixed set of cells that distinguishes all Hadamard matrices of order $n$ has more than $n^2/4$ cells, yet $O(N)$ adaptive queries identify every one of them with certainty. More generally, suppose that for every codeword of a binary code of length $\ell$, observing each coordinate independently with probability $p$ leaves an expected number of competing codewords at most $1/2$. Then $O(p\ell)$ deterministic adaptive queries identify every codeword. For example, for $t\ge1$ and $m\ge2$, $O(t2^t\log m)$ such queries identify every function computed by a decision tree of depth $t$ on $m$ variables, improving Bshouty's deterministic bound $O(t4^t\log m)$.

The local counting theorem, the adaptive identification theorem and their main consequences are formally verified in Lean 4, incorporating lattice results from Blackthorn's formalization.

## What is new

Write $N=n^2/\log n$.

| Question&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp;&nbsp; | Earlier results | This paper |
|---|---|---|
| How many Hadamard matrices of order $n$ are there? | [Blackthorn](https://hexagonmath.org/pdf/2612.00850v1): at most $\exp(O(N))$. | The same bound holds locally: at most $\exp(O(d/\log n))$ Hadamard matrices differ from a given sign matrix in at most $d$ entries, for $n\le d\le n^2$ (Theorem 1.2). |
| How many random entries determine a Hadamard matrix? | [Kline (2019)](https://doi.org/10.1016/j.tcs.2019.01.025): one can expect recovery after $O(N)$ random entries are **deleted**. | $O(N)$ uniformly random **observed** entries determine each fixed Hadamard matrix with probability tending to one (Theorem 1.1). |
| How large must a fixed set of cells be to distinguish every Hadamard matrix? | Trivially, all $n^2$ cells suffice. | More than $n^2/4$, at every order $n\ge2$ admitting a Hadamard matrix (Proposition 1.3). |
| What if the observations are adaptive? | Trivially, querying all $n^2$ entries. | $O(N)$ adaptive queries identify every Hadamard matrix of order $n$ with certainty (Corollary 1.10). |
| Can one predict a single unseen entry? | Blackthorn asks whether there are at least $\exp(cN)$ Hadamard matrices of order $n$ for infinitely many $n$. | Along any infinite set of orders at which Hadamard matrices exist, there are $\exp(o(N))$ of them exactly when, after $o(N)$ uniformly random entries of a uniformly random Hadamard matrix are revealed, the best predictor of a random unseen entry errs with probability tending to zero (Corollaries 1.5 and 1.6). |
| How many adaptive queries identify a codeword of a binary code? | The general bound of Hegedűs and Moshkov ([Bshouty](https://arxiv.org/abs/1706.03935), Lemma 3) gives $O((p\ell)^2/\log(2+p\ell))$ under our sampling hypothesis with $p\le1/2$. | $O(p\ell)$ deterministic adaptive queries (Theorem 1.9). |
| How many queries identify a function computed by a decision tree of depth at most $t$ on $m$ variables? | [Bshouty](https://arxiv.org/pdf/1706.03935#page=39), Theorem 8: $O(t4^t\log m)$ deterministic queries. | $O(t2^t\log m)$ deterministic adaptive queries (Corollary 7.5). |

The sampling hypothesis of Theorem 1.9 is that, for every codeword of a binary code of length $\ell$, observing each coordinate independently with probability $p$ leaves an expected number of competing codewords at most $1/2$. The decision-tree bound holds for $t\ge1$ and $m\ge2$; for $1\le t\le m/2$ it is within a factor $O(t)$ of the lower bound $\Omega(2^t\log m)$. The same number of queries was known, even nonadaptively, for functions of at most $t$ variables (Bshouty and Costa), and Bshouty and Haddad-Zaknoon give polynomial-time algorithms using $2^{5.83t}+2^{2t+o(t)}\log m$ queries (deterministic) and $\tilde O(4^t)+2^t\log m$ (randomized); our bound is the smaller one when $\log m$ is small compared with $2^t/t$, and the randomized bound when $\log m$ is large compared with $2^t$ times a polynomial in $t$. We do not consider the running time of our adaptive strategies, and the proofs of the recovery results give no efficient decoder.

**Formal verification.** The main results are formalized in Lean 4 with Mathlib. The adaptive identification theorem and its decision-tree application are verified in full, as are Propositions 1.3 and 5.2. Since version 1.1, the local counting theorem and its main consequences (Theorem 1.1 and Corollaries 1.5–1.7 and 1.10) are verified too, incorporating lattice results from Blackthorn's formalization, a copy of part of which is included. The formalization contains no unfinished proofs and uses only Lean's standard axioms. Details are under [Paper and verification](#paper-and-verification).

The following are not new. The lattice inputs are Blackthorn's, and rest on Letwin, Reis and Rothvoss, on Stuhler, on Regev and Stephens-Davidowitz, and on Banaszczyk. Entropy inequalities for sums are classical in additive combinatorics. The paper says explicitly which step of Blackthorn's Theorem 3.1 it applies to arbitrary rational subspaces (Lemma 2.7, checked by reconstruction); that use is not covered by Blackthorn's Lean files; our formalization derives it from the dual volume identity and results proved there.

These statements are bounded by the sources we searched ([prior-art searches](audit/prior-art/), [rescan before release](audit/reports/p1-rescan-2026-12-20.md)).

## Earlier work

Blackthorn proved the upper bound $\exp(O(n^2/\log n))$ on the number of Hadamard matrices of order $n$; his preprint is not refereed; its hosting record describes the text as primarily AI-generated and states that none of it "has been checked and understood by any human". The paper relies on Blackthorn's lattice results and determinant-potential method. Blackthorn reports a Lean formalization of every numbered result of Sections 2 to 5 of his preprint except Remarks 2.5, 3.2 and 4.5. Version 1.1 of our formalization includes an adapted copy of the part it uses and builds on its lattice results. Bshouty's survey of exact learning from membership queries gives the earlier deterministic decision-tree bound $O(t4^t\log m)$, and credits a general bound to Hegedűs and Moshkov.

[Blackthorn, preprint (December 2026)](https://hexagonmath.org/pdf/2612.00850v1) · [Blackthorn, Lean 4 proofs, version 1.1.0](https://doi.org/10.5281/zenodo.24952985) · [Bshouty (2017)](https://arxiv.org/abs/1706.03935) · [Bshouty and Haddad-Zaknoon (2019)](https://arxiv.org/abs/1901.07750) · [Ferber, Jain and Zhao (2022)](https://doi.org/10.1017/S0963548321000377) · [Letwin, Reis and Rothvoss (2026)](https://arxiv.org/abs/2610.29238v2) · [Regev and Stephens-Davidowitz (2024)](https://doi.org/10.4007/annals.2024.199.1.1) · [Ó Catháin and Wanless (2015)](https://arxiv.org/abs/1502.02353) · [Kline (2019)](https://doi.org/10.1016/j.tcs.2019.01.025) · [Bshouty and Costa (2017)](https://arxiv.org/abs/1706.06934) · [Stepaniants (2026)](https://clopen.solutions/submissions/openproblemsinnla-fr-12-solution/v1/)

## Paper and verification

[Read the paper](paper/main.pdf) or [inspect the TeX source](paper/main.tex).
- Section 1 states the results and credits earlier work. Section 2 collects the lattice facts.
- Section 3 proves the one-level inequality, Section 4 the row bound, and Section 5 deduces the local count.
- Section 6 proves the recovery, counting and prediction results, and Section 7 the adaptive theorem and its decision-tree application.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorems 1.1 and 1.2; Corollaries 1.5, 1.6, 1.7 and 1.10 | yes | yes |
| Theorem 1.9, Lemma 7.4, Corollary 7.5 | yes | yes |
| Propositions 1.3 and 5.2 | yes | yes |
| Proposition 1.4 | yes | yes, except its last sentence |
| Remark 1.8 (noise) | yes | no |

The paper's proofs were checked by process-separated AI reviews and by an examination from a second model family; no independent human expert has examined them.

The directory [`lean/`](lean/) holds a Lean 4 formalization with Mathlib. It contains no `sorry`, and every formal proof uses only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The [CI workflow](.github/workflows/lean.yml) checks both on every change to the formalization.
- **In full.** Theorem 1.9, with the least distance allowed to be any positive integer lower bound (the formal constant is $K=1188$); Lemma 7.4 and Corollary 7.5, with a constant that does not depend on $m$ or $t$; Proposition 5.2, with a counting form of Chernoff's bound in place of Bernstein's inequality; Proposition 1.3; and Proposition 1.4 apart from its last sentence.
- **Theorem 1.2 (since version 1.1).** `LocalCount.local_count` proves the statement `LocalCountStatement` of Theorem 1.2. Version 1.0 proved only `local_count_of_inputs`: five lattice facts, taken as hypotheses, imply the statement of Theorem 1.2. The five facts are:
  1. three properties of the Gram determinant $H(V)$ of the lattice $V\cap\mathbb Z^m$ of a rational subspace $V$: $H\ge1$, $H=1$ on coordinate subspaces, and Stuhler's inequality $H(V\cap W)H(V+W)\le H(V)H(W)$;
  2. the volume identity for the projection of $V\cap\mathbb Z^m$ along a subspace $T\le V$;
  3. the volume identity for the dual of that lattice;
  4. the lattice-point bound of Lemma 2.2;
  5. the short-vector catalogue bound from Step 3 of the proof of Blackthorn's Theorem 3.1.

  Version 1.1 proves all five, in [`lean/LocalCount/Integration/`](lean/LocalCount/Integration/). Facts 1–3 are proved directly. Facts 4 and 5 are derived from results of Blackthorn's Lean formalization: his binomial bound on lattice points in a ball (`log_card_ball_le`) and his short-vector catalogue (`small_sublattice_vectors_ncard_le_of_short_vectors` with `exists_catalogue_span_vectors`). Our formalization derives the bound of Lemma 2.7, for arbitrary rational subspaces, from facts 3 and 5.
- **Blackthorn's formalization, included.** [`lean/vendor/`](lean/vendor/) holds a copy of the part of his Lean supplement that these results need (363 Lean files, Apache-2.0), including the reverse Minkowski formalization that the supplement bundles from another source. Nineteen files were adapted to the version of Mathlib used here, following renamed or changed Mathlib definitions; no result in them changed its meaning. [`lean/vendor/VENDOR.md`](lean/vendor/VENDOR.md) lists each change, and `lean/vendor/UPSTREAM.sha256` records the upstream files.
- **Consequences (since version 1.1).** Theorem 1.1, in all three observation models, and Corollaries 1.5, 1.6, 1.7 and 1.10 are proved in [`Unconditional.lean`](lean/LocalCount/Integration/Unconditional.lean), each from its version with Theorem 1.2 as a hypothesis.
- **Not formalized.** The last sentence of Proposition 1.4, which compares part (ii) with Theorem 1.1; Remark 1.8 (noise); and the comments in Remarks 2.8, 4.2 and 7.3.
- **Changes of route.** Lemma 5.1 is proved without projections, by Parseval's identity and Cauchy–Schwarz. The coordinate step in Lemma 2.9 comes from Stuhler's inequality. The entropy inequalities are used in finite form. In the proof of Lemma 3.2 a pointwise AM–GM bound replaces a use of Cauchy–Schwarz. Theorem 4.1 uses a shorter dyadic schedule of stages. Section 5 splits at $d=n^2/\log^6 n$ rather than $n^2/\log^4 n$ and uses a recursion over decreasing sums.

To build locally (needs `elan`; downloads the Mathlib cache): `make lean` builds the version 1.0 targets and compares their axiom report with [`evidence/lean-axioms.txt`](evidence/lean-axioms.txt); `make lean-v1.1` compiles the vendored files (the Mathlib cache does not cover them), the proofs of the five lattice facts, Theorem 1.2 and its consequences, and compares the axiom report of Theorem 1.2 and its seven formalized consequences with [`evidence/lean-axioms-v1.1.txt`](evidence/lean-axioms-v1.1.txt).

No result depends on a numerical computation.

Jeffery Kline directed the work and used AI in deriving, checking and writing it. No independent human expert has examined the proofs.

## Citation

Jeffery Kline, *A Hadamard matrix is determined by a vanishing fraction of its entries*, version 1.1.0, [doi:10.5281/zenodo.25452098](https://doi.org/10.5281/zenodo.25452098). Version 1.0.0: [doi:10.5281/zenodo.25435808](https://doi.org/10.5281/zenodo.25435808). All versions: [doi:10.5281/zenodo.25435807](https://doi.org/10.5281/zenodo.25435807). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.04862](https://hexagonmath.org/abs/2612.04862) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

The paper and code are available under GPL-3.0-only, except the Lean files under `lean/vendor/`, which come from Benedek Blackthorn's Lean supplement (including the reverse Minkowski formalization it bundles) and remain under Apache-2.0, with the copyright and attribution notices in the `LICENSE` and `NOTICE` files of its subdirectories. The paper itself (`paper/main.tex` and `paper/main.pdf`) is also available under CC BY 4.0. [License](LICENSE) · [Citation metadata](CITATION.cff) · [Corrections and versions](CORRECTIONS.md)
