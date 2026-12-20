# Axis C — front matter and consequences (manuscript audit r1)

Target: frozen `main.tex` / `main.pdf`. Scope: abstract; Section 1 (Thm 1.1 statement, Cor 1.2 and the
sentence after it, the pigeonhole paragraph and table, Prop 1.3, Cor 1.4 and the sentence after it,
Remark 1.5, §1.2 Method, Earlier work, Organization, Notation); Section 6; "Status of this draft";
"Role of AI"; writing-log changes 6, 7, 8. Theorem 1.1, Theorem 4.1 and Proposition 3.1 are black boxes.
Numbering is that of the compiled PDF (checked with `pdftotext`: Def 2.1, Lemmas 2.2–2.5, Def 2.6,
Lemma 2.7 cheap projections, Remark 2.8, Lemma 2.9 rank, Lemma 2.10 anchors, Prop 3.1, Lemmas 3.2–3.3,
Thm 4.1, Remark 4.2, Lemma 5.1, Prop 5.2; no "??" in the PDF text).

Side note: the writing-log source map uses older numbers (it calls cheap projections Lemma 2.6, rank
Lemma 2.7, anchors Lemma 2.8). The manuscript's \ref's are automatic and correct; only the log is stale.

## 0. Independent reconstructions (written before reading Section 6)

**Cor 1.2.** For a fixed Y ≠ H with difference set D, |D| = d ≥ n (Lemma 5.1; I re-derived it: x = y_i − h_i
lies in span{h_j : j ∈ R}, the projector P has diagonal r/n, so 2 ≤ |x_c| ≤ sqrt(r/n)·||x||_2 = sqrt(r/n)·2|supp x|^{1/2},
giving |supp x| ≥ n/r and total ≥ n). Miss probabilities: Bernoulli (1−q)^d ≤ e^{−qd}; with replacement
(1−d/n²)^k with k = ⌈qn²⌉ ≥ qn², ≤ e^{−qd}; without replacement C(n²−d,k)/C(n²,k) = ∏_{i<k}(n²−d−i)/(n²−i) ≤ (1−d/n²)^k ≤ e^{−qd}
(needs k ≤ n², i.e. q ≤ 1). Union bound over Y grouped by exact distance; replacing the exact-distance count by
N_H(d) only enlarges it. N_H(d) ≤ e^{Cd/log n} for n ≤ d ≤ n² (Thm 1.1). If q ≥ 2C/log n then
e^{Cd/log n − qd} ≤ e^{−qd/2}; sum over n ≤ d ≤ n² is ≤ (n² − n + 1)e^{−qn/2} ≤ n²e^{−qn/2}. Agrees with WL change 8.

**Prop 1.3.** Condition on M = μ with |μ| ≤ b; X is still uniform on F by independence. The ≤ 2^{|μ|} ≤ 2^b
classes of F by restriction to μ; classes of size ≤ B hold ≤ 2^b·B members. So P(class of X has size ≤ B | M=μ)
≤ 2^b B/|F|. Average over μ. (i): B = 1 gives p ≤ 2^{b_n}/|H_n|, log|H_n| ≤ b_n log 2 + log(1/p) = o(N_n).
(ii): 2^b ≤ e^{cN_n/2}, so ≤ e^{cN_n/2 − cN_n}. (Pigeonhole also holds for adaptively chosen binary queries:
a depth-b decision tree has ≤ 2^b leaves; not needed.)

**Cor 1.4.** e_b := min over predictors f(M, X|_M, z) of P(f ≠ X_Z), Z uniform on [n²]∖M given M. The objective
is E[(n²−b)^{−1} Σ_{z∉M} P(f(·,z) ≠ X_z | M, X|_M)], minimised pointwise by the coordinatewise MAP value, so
e_b = E[(n²−b)^{−1} Σ_{z∉M} min(p_z, 1−p_z)] and, for Ĥ = MAP completion, E D' = (n²−b)e_b. Randomised predictors
cannot do better. Chain: log|F| = H(X) = H(X|M) ≤ H(X|_M, D' | M) + H(X | M, X|_M, D') ≤ b log 2 + log(n²+1)
+ E log #(support), and the support lies in H_n ∩ Ball(Ĥ, D') ⊆ Ball(Ĥ, max(n,D')). Since n ≤ max(n,D') ≤ n²,
Thm 1.1 applies to the (random, non-Hadamard) center Ĥ pointwise; max(n,D') ≤ n + D'. Same as notes (131).
Consequence (WL change 7): if log|F| ≥ cN_n and b log 2 ≤ cN_n/4, then
(3c/4)N_n − log(n²+1) − Cn/log n ≤ C(n²−b)e_b/log n ≤ C N_n e_b, so
e_b ≥ 3c/(4C) − [log(n²+1) + Cn/log n]/(C N_n) ≥ c/(2C) as soon as log(n²+1) + Cn/log n ≤ c n²/(4 log n),
i.e. for n ≥ n_0(c, C). Confirmed; "n large" means large depending on c.

**Remark 1.5.** Y beats or ties H iff, among the X observations falling in D (counted per draw), at least half
were flipped (outside D the two agree identically). Given X, #flips ~ Bin(X, η); Hoeffding: P(Bin(X,η) ≥ X/2) ≤
exp(−2X(1/2−η)²) = exp(−X(1−2η)²/2), also true (=1) at X = 0. Ties are included in the bad event, so the
complement is strict uniqueness. With θ = (1−2η)²/2 ∈ (0, 1/2]: Bernoulli E e^{−θX} = (1−q(1−e^{−θ}))^d;
with replacement (1−(d/n²)(1−e^{−θ}))^k; both ≤ exp(−qd(1−e^{−θ})). Without replacement: e^{−θx} is convex,
so the hypergeometric MGF is ≤ the binomial one (Hoeffding 1963, sampling-without-replacement comparison).
g(θ) = 1 − e^{−θ} − θ/2 is concave with g(0) = 0, g(1) ≈ 0.132 > 0, so g ≥ 0 on [0,1]. Per-rival bound
exp(−qd(1−2η)²/4). With q(1−2η)² ≥ 8C/log n, Cd/log n ≤ qd(1−2η)²/8, sum ≤ n² exp(−q(1−2η)²n/8). Agrees with
WL change 6.

## 1. Per-claim table

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| Abs.1 | "Blackthorn proved ... at most exp(O(n²/log n))" | CONFIRMED | Bl text abstract and Thm 3.1 (log max(1,H(n)) ≤ Cn²/log(3n), n ≥ 2). See Status row for the preprint's status. | no |
| Abs.2 | local form: every sign H, n ≤ d ≤ n², ≤ exp(Cd/log n), C absolute | IMPRECISE | Matches Thm 1.1 except that "n ≥ 2" is dropped (log n = 0 at n = 1). | cosmetic |
| Abs.3 | "The center H need not be a Hadamard matrix" | CONFIRMED | Thm 1.1 quantifies over every n×n sign matrix. | no |
| Abs.4 | "At d = n² this is Blackthorn's bound" | CONFIRMED | N_H(n²) = \|H_n\| for every H; Cn²/log n vs Cn²/log(3n) agree up to the constant for n ≥ 2. | no |
| Abs.5 | fixed target, uniform O(n²/log n) entries determine it, prob → 1 | CONFIRMED | Cor 1.2 with q = C'/log n; failure n²e^{−C'n/(2log n)} → 0, uniformly in the target. | no |
| Abs.6 | pigeonhole: positive fraction from o(n²/log n) entries ⇒ exp(o(n²/log n)) | IMPRECISE | True by Prop 1.3(i), but needs: observations independent of the target (or adaptive binary queries), fixed success p > 0, and every large order; on a subsequence it gives the improvement only on that subsequence. "Recovering" means information-theoretic determination. | cosmetic |
| Abs.7 | "at any orders where \|H_n\| ≥ exp(cn²/log n), our sample size is optimal up to a constant factor. Whether such orders exist is Blackthorn's open question." | IMPRECISE | Optimality is Prop 1.3(ii), correct per order (for the average over targets). But "whether such orders exist" is trivial for any finite set (take c small); Blackthorn §6 asks for some c > 0 and infinitely many n (Bl text, last line of §6). | cosmetic |
| Abs.8 | "A minimax argument fixes, in advance, the random coordinate sets"; losses multiply to a bounded product | IMPRECISE | Lemma 3.3 and the paragraph after it fix a law μ on coordinate sets, not the sets. The product claim matches Thm 4.1 "All levels". | cosmetic |
| §1.def | N_H(d), labelled counts, natural logs | CONFIRMED | Lines 57–60. | no |
| §1.FJZ | FJZ Thm 1.2 bound 2^{(1/2−c)n²}; FJZ Conj 1.3 2^{O(n log n)} | CONFIRMED | Bl text p. 2 cites both with these numbers. Not checked against FJZ itself. | no |
| §1.St | Stepaniants \|H_{2m}\| ≥ m!\|H_m\|² "gives log\|H_n\| ≥ (1/4+o(1)) n log² n on powers of two" | IMPRECISE | True but understated, and the constant is in the wrong base. Unrolling f(n) ≥ log((n/2)!) + 2f(n/2) gives f(n) ≥ (1/(4 log 2) + o(1)) n log² n in natural logs. Bl §6 states log₂ H(n) ≥ (1/4+o(1)) n (log₂ n)², which is the same thing. Bl §6 also credits Stepaniants with 1/8 and itself with 1/4. | cosmetic |
| §1.Bl6 | Blackthorn's question; height ~ n/log n partial Hadamards attain the scale (Thm 4.4) | CONFIRMED | Bl text: §6 question; Thm 4.4(2) for multiples of four. | no |
| §1.afterThm | d = n² case; distance ≥ n (Lemma 5.1, OW Thm 4); uniform in center | CONFIRMED | Re-derived Lemma 5.1 (§0). OW Thm 4 not checked against OW. | no |
| Cor 1.2 miss | miss prob ≤ e^{−qd} in all three models | CONFIRMED | §0; uses q ≤ 1 for the fixed-size model, which the statement has. | no |
| Cor 1.2 chain | Σ_{d=n}^{n²} N_H(d)e^{−qd} ≤ Σ_{d≥n} e^{Cd/log n−qd} ≤ Σ_{d=n}^{n²} e^{−qd/2} ≤ n²e^{−qn/2} | IMPRECISE | The middle sum is over all d ≥ n. That makes the second "≤" false as written (an infinite sum is not ≤ its finite truncation), and Thm 1.1 is not available for d > n². Replacing Σ_{d≥n} by Σ_{d=n}^{n²} gives a correct chain. | cosmetic |
| Cor 1.2 const (WL 8) | C' = 2C, q ∈ [C'/log n, 1], failure ≤ n²e^{−qn/2}, per fixed target | CONFIRMED | §0. Valid for every n ≥ 2, vacuously so when C'/log n > 1. | no |
| Cor 1.2 after | "⌈C'N_n⌉ uniformly random entries ... with probability at least 1 − n²e^{−C'n/(2 log n)}" | IMPRECISE | Follows from Cor 1.2 with q = C'/log n only when q ≤ 1, i.e. n ≥ e^{C'}. Below that, ⌈C'N_n⌉ > n² and the fixed-size sample does not exist. The notes (§42.5 end) say "capped at all entries". The disclaimers (per target; no decoder) are accurate. | cosmetic |
| §1.1 pigeon para | b cells independent of uniform target, success p ⇒ p\|F\| ≤ 2^b | CONFIRMED | §0 (B = 1 case of Prop 1.3). | no |
| Table row 1 | O(n² log log n/log n) entries, direct localization (Remark 4.2) ⇒ O(n² log log n/log n) | IMPRECISE | The pigeonhole implication is fine, but the sufficiency rests on Remark 4.2, which is a sketch ("the same accounting gives"). It also needs Prop 5.2 for d < n²/log⁴ n because of the additive n^{39/20}; the Remark says "combined with Section 5", so that part is covered. The table does not say this row is sketched (WL flag F5). | cosmetic |
| Table row 2 / heading | Cor 1.2 ⇒ "Implied bound on log\|H_n\|": O(n²/log n), Blackthorn's bound | IMPRECISE | Arithmetically correct (b = ⌈C'N_n⌉, p → 1 gives log\|H_n\| ≤ b log 2 + o(1)). But Cor 1.2 depends on Thm 1.1, which at d = n² already contains Blackthorn's bound and uses his method. So this row checks consistency; it is not an independent derivation. A reader could take "implied" as a new proof of [Bl]. | cosmetic |
| Table row 3 | o(n²/log n) for a positive fraction ⇒ o(n²/log n), improving [Bl] | CONFIRMED | Prop 1.3(i). | no |
| §1.1 gap sentence | "remaining gap ... is a single vanishing factor in the number of observations" | CONFIRMED | Correct as a sufficiency statement: o(·) recovery suffices by Prop 1.3(i). The converse (an improved count ⇒ o(·) recovery) is not claimed. | no |
| Prop 1.3 main | P(#{Y ∈ F: Y = X on M} ≤ B) ≤ 2^b B/\|F\| | CONFIRMED | §0; Section 6 proof is the same. | no |
| Prop 1.3(i) | fixed p, b_n = o(N_n), all large n ⇒ log\|H_n\| = o(N_n) | CONFIRMED | §0. Cosmetic: the "random set" in (i)/(ii) is implicitly the proposition's M (independent of X). The uniform X needs H_n ≠ ∅, so the conclusion is over the n with H_n ≠ ∅, or read it as log max(1,\|H_n\|). | no |
| Prop 1.3(ii) | log\|H_n\| ≥ cN_n, ≤ cN_n/(2 log 2) cells ⇒ success ≤ e^{−cN_n/2} | CONFIRMED | §0. (The Bernoulli model has unbounded size; for it, (ii) needs a tail cut. The fixed-size model, which is enough for "optimal", is covered.) | no |
| Prop 1.3 optimality + proof's last sentence | per-target success of Cor 1.2 ⇒ success for a uniformly random target | CONFIRMED | Average the per-target bound over H ∈ H_n. The mask law does not depend on H, so P(success) ≥ 1 − n²e^{−C'n/(2log n)}. Hence on 𝒩 the sample size is within the factor 2C' log 2/c. | no |
| Cor 1.4 e_b | "least possible probability of error averaged over a uniformly random unrevealed cell" is well defined and equals the Bayes (coordinatewise MAP) error | CONFIRMED | §0. Cosmetic: Ĥ should use a fixed tie-breaking rule, so that Ĥ is a function of (M, X\|_M). | no |
| Cor 1.4 ED' | E D' = (n²−b)e_b | CONFIRMED | §0. | no |
| Cor 1.4 chain | H(X\|M) ≤ H(X\|_M\|M) + H(D') + E log max(1, N_Ĥ(max(n,D'))) | CONFIRMED | §0. Independence of M and X gives log\|F\| = H(X\|M). The conditional support lies in H_n ∩ ball. H(D') ≤ log(n²+1). | no |
| Cor 1.4 Thm 1.1 use | d = max(n,D') ∈ [n, n²]; non-Hadamard center | CONFIRMED | D' ≤ n² − b ≤ n². Thm 1.1 is uniform over sign centers, so it applies pointwise in the random Ĥ. E max(n,D') ≤ n + E D'. | no |
| Cor 1.4 vs notes | matches notes eq. (131) | CONFIRMED | private-notes/1.md §42.6, bullet 4: identical inequality. | no |
| Cor 1.4 consequence (WL 7) | log\|F\| ≥ cN_n, b ≤ cN_n/(4 log 2), n large ⇒ e_b ≥ c/(2C) | CONFIRMED | §0. The threshold n_0 depends on c (and C). The gloss "a constant fraction of the remaining entries cannot be predicted" means the best predictor's mean error rate is ≥ c/(2C). | no |
| Cor 1.4 Rem 4.2 sentence | with Remark 4.2 "the last term would carry an extra factor log(e/e_b)" | IMPRECISE | Heuristically right: x log(en²/x) is concave on [0, n²], and Jensen gives a factor log(en²/E max(n,D')) ≈ log(e/e_b) when b ≪ n² and n ≪ n²e_b. But the factor is not exactly log(e/e_b), Remark 4.2 adds an O(n^{39/20}) term, and Remark 4.2 is itself a sketch. "Of order" would be accurate. | cosmetic |
| Rem 1.5 statement | H uniquely minimises disagreements w.p. ≥ 1 − n²e^{−q(1−2η)²n/8} once q(1−2η)² ≥ 8C/log n | IMPRECISE | The bound is correct (§0), but the statement does not say (a) that the setting is Cor 1.2's (H ∈ H_n fixed, one of the three models, q ≤ 1), (b) that the minimum is over H_n, or (c) that with replacement each draw is flipped independently and disagreements are counted per draw. The source notes (private-notes/4.md) state (c). | cosmetic |
| Rem 1.5 Hoeffding | conditional bound exp(−X(1−2η)²/2); ties handled | CONFIRMED | §0. The bad event is "ties or beats", so its complement is strict uniqueness. X = 0 is covered. | no |
| Rem 1.5 convex order | E e^{−θX} without replacement ≤ with replacement [Ho, Thm 4] | CONFIRMED | Math checked (§0). The theorem number matches my recollection of Hoeffding 1963 §6 but was not checked against the paper (WL F7). | no |
| Rem 1.5 MGF | E e^{−θX} ≤ exp(−qd(1−e^{−θ})) ≤ exp(−qdθ/2), 0 ≤ θ ≤ 1 | CONFIRMED | §0, all three models. | no |
| Rem 1.5 threshold (WL 6) | θ = (1−2η)²/2; per-rival exp(−qd(1−2η)²/4); threshold 8C/log n; failure n²e^{−q(1−2η)²n/8} | CONFIRMED | §0. The notes had an unspecified C'; the explicit 8C is correct. | no |
| §1.2 ¶1–2 | Blackthorn's three-part split; anchors ≈ m log R/log m; Lemma 2.2 cost ≈ (u/R²)log(em/u); location cost u log(em/u) | CONFIRMED | Consistent with Lemma 2.2 (N = u, h = m/u, D = R gives (u/R²)log(3mR²/u)), Lemma 2.10 with μ = δ_[m], and Remark 4.2. "About" covers the log R² term. | no |
| §1.2 one-level form | 1 + H_k ≤ (1 + Ca^{−1/3})(1 + H_{kc}), a = log(em/(ku)), c = ⌊e^{a/2}⌋ | CONFIRMED | Algebraically equivalent to Prop 3.1 eq. (3.1): (1+x)(1+P) = 1 + (1+x)P + x. Here C = C_2. | no |
| §1.2 iteration | "Iterating from dense sums down to single rows, a drops geometrically" | IMPRECISE | Direction reversed. a = log(em/(ku)) decreases as k grows: Thm 4.1 has a_{i+1} ≤ (3/4)a_i along k_0 = 1 < k_1 < … (toward dense sums). Going from dense sums down to single rows, a grows geometrically. The bounded-sum conclusion is right. | cosmetic |
| §1.2 ¶4–5 | entropy decoding with pivots (Lemma 2.9); minimax law fixed before anchors and determined by current lists; Thm 1.1 from Thm 4.1 + Prop 5.2 | CONFIRMED | Consistent with the statements of Lemmas 3.2–3.3, the paragraph after Lemma 3.3, Prop 3.1 ("determined by ..."), and Section 5. | no |
| EW lattice | Bl Prop 2.3 rests on LRR; potential uses Stuhler; Step 3 uses RSD + Banaszczyk; Lean of Prop 2.3 and inputs | CONFIRMED | Bl text: LRR (abstract), Stuhler (line ~437, via [25] Lemma 2.4), RSD and Banaszczyk (p. 3 and Step 3). Bl's "Formal verification" covers every numbered result of §§2–5 and the LRR existence direction, so the manuscript understates rather than overstates it. | no |
| EW novelty | "We are not aware of an earlier local count, of a recovery statement from o(n²) random entries ..., or of the combination ..." | UNVERIFIABLE | Not re-searched in this axis. The round-2 priority report (prior audit) found R1 not found and R2 related only to the author's TCS 2019 paper. Note: the private-notes/4.md notes record that recovery from εn² entries (fixed ε) already follows from (S) plus Blackthorn's global bound. The "o(n²)" bar is therefore low, though the claim stays accurate as a literature statement. | no |
| EW [Kl] | [Kl] recovers H after O(n²/log n) random deletions; opposite regime | CONFIRMED | Supported by a secondary source quoted in the round-2 priority report (Wikipedia citing TCS 778 (2019)). Not checked against the paper. | no |
| EW trades | "Theorem 1.1 counts all trades of size at most d" | IMPRECISE | It bounds their number (N_H(d) − 1 trades for Hadamard H). It does not count them. | cosmetic |
| Org/Notation/refs | section map; N_n, C (from Thm 1.1), C' = 2C, c; cross-references in my sections | CONFIRMED | Each consequence names "C from Theorem 1.1" explicitly. C' is defined in Cor 1.2 and fixed in its proof. All \ref targets in §1 and §6 resolve to the intended items (PDF text). Minor: Section 6 also proves Prop 1.3 and Remark 1.5, not only corollaries. | no |
| Status | "Process-separated AI reviews checked ... in those notes, with no errors found; they did not check this manuscript; no independent human expert" | IMPRECISE | Accurate as far as it goes (round-2 ledger: 96 claims, 0 wrong/gap/must-fix, 6 cosmetic). It leaves out three caveats the prior audits recorded. (1) All round-2 reviewers and the coordinator share one model family (r2 ledger, gate 1). (2) The paper relies on Blackthorn's unrefereed preprint, which the Hexagon record reports as primarily AI-generated with no human check (round-1 ledger, item 4; not re-verified here). (3) Lemma 2.7 applies an internal step of Bl's proof (Step 3) to arbitrary rational W, and that extension is not covered by Bl's Lean (round-1 ledger, item 4). The round-1 ledger recommends that any paper "say so". | **must-fix** |
| Role of AI | "AI assisted the derivations ... Process-separated AI reviews checked the proofs" | IMPRECISE | (1) Understates AI's role. private-notes/1.md is an AI agent's single-context research report (its header; the round-2 record calls §42 "the other agent's" claim), and the manuscript was assembled from it by an AI under the author's direction. "Assisted" does not describe that. (2) "checked the proofs" contradicts the Status section, which says the reviews checked the notes, not this manuscript. | **must-fix** |

## 2. Coverage

Checkable statements in the axis: 49 rows above. WL changes 6, 7, 8 are folded into "Rem 1.5 threshold (WL 6)",
"Cor 1.4 consequence (WL 7)" and "Cor 1.2 const (WL 8)". All 49 were checked. Not reached or not replayable:
the external citations' internal numbering against the original papers (FJZ Thm 1.2 / Conj 1.3, OW Thm 4,
Hoeffding Thm 4, TCS 2019 content). I checked them only against Blackthorn's text or prior-audit records.
I did no fresh priority search ("We are not aware" row marked UNVERIFIABLE). Theorem 1.1, Theorem 4.1,
Proposition 3.1 and Remark 4.2's accounting are black boxes per assignment.

## 3. Suggested edits (prose only; no new claims)

1. **Status (must-fix).** Append: "All of these reviews used AI systems from a single model family. The lattice
   inputs come from Blackthorn's preprint [Bl], which is not refereed; its hosting record describes the text as
   primarily AI-generated and not checked by a human. Blackthorn reports a Lean formalization of its numbered
   results [BlLean], which we have not replayed. Lemma 2.7 applies a step inside the proof of [Bl, Theorem 3.1]
   to arbitrary rational subspaces, and that use is not covered by the formalization." (Verify the Hexagon
   wording before release; I took it from the round-1 ledger.)
2. **Role of AI (must-fix).** Replace with: "The derivations in the research notes on which this draft rests
   were produced by AI systems working under the author's direction, and the manuscript was assembled from
   those notes with AI assistance. Process-separated AI reviews checked the proofs in the notes, not this
   manuscript; they are not independent expert peer review." (Author to confirm the exact division of labour.)
3. Abstract ¶1: "For every $n\ge2$, every $n\times n$ sign matrix $H$ and every $d$ with $n\le d\le n^2$, ..."
4. Abstract ¶2: "By the pigeonhole principle, recovering a positive fraction of the Hadamard matrices of every
   large order from $o(n^2/\log n)$ random entries would improve Blackthorn's bound to $\exp(o(n^2/\log n))$.
   Conversely, at orders where the number of Hadamard matrices is at least $\exp(cn^2/\log n)$, our sample size
   is optimal up to a constant factor. Whether infinitely many such orders exist, for some fixed $c>0$, is
   Blackthorn's open question."
5. Abstract ¶3: "A minimax argument fixes, in advance, the law of the random coordinate sets used to select
   anchor rows."
6. §1 Stepaniants sentence: "... which gives $\log_2|\Hn|\ge(1/4+o(1))\,n\log_2^2 n$ on powers of two
   (\cite[\S6]{Bl}) ..." or, keeping natural logs, "$\log|\Hn|\ge(1/(4\log2)+o(1))\,n\log^2 n$".
7. Proof of Cor 1.2: replace "$\le\sum_{d\ge n}e^{Cd/\log n-qd}$" by "$\le\sum_{d=n}^{n^2}e^{Cd/\log n-qd}$".
8. Sentence after Cor 1.2: "In particular, for $n\ge e^{C'}$, $\lceil C'N_n\rceil$ uniformly random entries
   determine ..." (or add "(all entries if this exceeds $n^2$)").
9. Table: Source of row 1 → "direct localization (sketch, Remark~\ref{rem:direct})". Column heading →
   "Bound on $\log|\Hn|$ given by Proposition~\ref{prop:pigeon}". Optionally add after the table: "The second
   row is a consistency check: Corollary~\ref{cor:recovery} itself rests on Theorem~\ref{thm:main}, which
   contains Blackthorn's bound."
10. Prop 1.3(i),(ii): "a random set of $b_n$ cells, independent of $X$, ..." and "every random set of at most
    $cN_n/(2\log2)$ cells, independent of $X$, ...".
11. Cor 1.4 proof: "take a most likely value at every unrevealed cell, ties broken by a fixed rule".
12. After Cor 1.4: "once $b\le cN_n/(4\log2)$ and $n$ is large enough in terms of $c$: ... the best predictor
    errs on a constant fraction of the remaining entries, on average." And: "the last term would carry an extra
    factor of order $\log(e/e_b)$, the cost of locating the prediction errors, and an additive $O(n^{39/20})$."
13. Remark 1.5: "In the setting of Corollary~\ref{cor:recovery}, if each observation is independently flipped
    with probability $\eta<1/2$ (each draw separately, in the model with replacement), then $H$ uniquely
    minimizes, over $\Hn$, the number of disagreements with the observations, ..."
14. §1.2: "Along the levels $k=1,c_0,c_0c_1,\ldots$ toward dense sums, $a$ drops geometrically, so the losses
    $a^{-1/3}$ have a bounded sum ..."
15. Earlier work: "Theorem~\ref{thm:main} bounds the number of trades of size at most $d$ in a fixed Hadamard
    matrix."
16. (Writing log only) update the source-map lemma numbers to the compiled ones (2.7 cheap projections,
    2.9 rank, 2.10 anchors).

I did not verify the edits by recompiling. Each one is a wording change backed by the derivation in §0 or by
the cited source text.

## 4. Verdict

No mathematical error in the axis. All three consequences (Cor 1.2, Prop 1.3, Cor 1.4) and Remark 1.5 follow
from Theorem 1.1 as stated, with the stated constants (WL changes 6, 7, 8 confirmed). The front matter does not
overclaim the mathematics. The fixes are quantifier and wording repairs, plus two must-fix disclosure items
(Status, Role of AI).

```
VERDICT
claims_total: 49
claims_checked: 49
confirmed: 33  wrong: 0  overclaim: 0  gap: 0  imprecise: 15  unverifiable: 1
must_fix: 2
verdict: SURVIVES-WITH-FIXES
```
