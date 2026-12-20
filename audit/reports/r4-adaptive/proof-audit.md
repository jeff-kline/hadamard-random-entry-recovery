initial.md sha256: b7d4cc901ac97804e1a5bbd6d96d42eb9eeca7fa24250d7f271cbca0767304ca

# r4-adaptive, Stage 2: proof audit of §69 (proof.md)

proof.md sha256 2d939c2e… matches `inputs.sha256`. Read after initial.md was saved and hashed.
Stage 1 erratum (initial.md is frozen): in §3 the bullet on codes with all pairwise distances ≥ cM
contains a garbled clause ("Mλ ≥ 2 log|C|·(1/2)/..."). Intended: (267) at such codes forces
Mλ ≳ log|C|/c', so depth O(log|C|/c) is O(Mλ) for fixed c. No conclusion depends on it.

Stage 1 question 1 (how the active set is kept O(diameter)) is answered by (266): the active
region of layer j+1 is S_{j+1}, and its size is bounded by a derandomized union bound over walks,
not by halving. This is the step that avoids the Hegedűs-type log|C| loss.

## Load-bearing chain, step by step

**(264), weight sum.** Per step: Σ_{y≠x} e^{−λd} ≤ 1/(2h) by (263), times at most h deadline choices
(layer j has h−j ≤ h times), so ≤ 1/2 per step and ≤ 2^{−s} for length s; Σ_{s≥1} ≤ 1. CONFIRMED.

**(264), update factor.** For P uniform of size k = ⌈q b⌉ in a block of size b and a fixed U of size u,
P(P ∩ U = ∅) = C(b−u,k)/C(b,k) ≤ (1−u/b)^k ≤ e^{−qu}. So E[1·e^{qu}] ≤ 1. Checked exactly for
b < 80, u ≤ b, eight values of q: no violation. CONFIRMED.

**(264), averaging and adaptivity.** The expected new total is Σ w·E[factor] ≤ Σ w, so some P_t keeps the
sum. The choice needs only the current block. The potential is defined over all walks (in all of C)
before any sample; later blocks and the witness walk may depend on answers, because the inequality
holds for every walk simultaneously. Surviving ⇔ D_e ∩ P_t = ∅ for all t ≤ i_e, which is the stated
hypothesis. Weights ≥ 0 and total ≤ 1 give final weight ≤ 1, i.e. qΣ_t|U_t| ≤ λΣ|D_e|, and
Σ_t|U_t| = |∪_e(D_e ∩ S_{i_e})| by disjointness of blocks. Walks with all deadlines ≤ the present have
received all their factors, so the bound holds at prefixes. CONFIRMED.

**(264), mixture over roots.** Root weight 1/|F_start| keeps the initial sum ≤ 1 and adds log|F_start|
to the right side. Roots range over the phase-j start family; the witness root x_{j,j} lies in it.
CONFIRMED.

**§69.3 nesting and loop (265).** Added coordinates come from S_j \ S_{j+1}, so S_{j+1} ⊆ S_j. Within a
phase S_j changes only at layer j−1, which precedes layer j, so S_j \ S_{j+1} is fixed after layer j
for the rest of the phase. After the loop every y ∈ F has ≤ ε_jD_i fresh disagreement with x_{j,i};
triangle inequality gives ≤ 2ε_jD_i per pair, and this persists as F shrinks. CONFIRMED.

**§69.3 outside bound.** [M] \ S_{i+1} = ∪_{j≤i}(S_j \ S_{j+1}); 2D_iΣ_j ε_j = 2D_i·π²/192 = 0.1028 D_i
< D_i/8. CONFIRMED (numerically and in closed form).

**§69.3 saturated case.** q_j is increasing in j, so the first saturated layer j* is a fixed index; layers
above it are never run, layers below it are run in every phase ≥ their index. At layer j* all of S_{j*}
is queried, so remaining pairs differ only outside S_{j*}, on < D_i/8 ≤ D_{i+1} coordinates. Layer-0
saturation means λ ≥ 1/256 (or 1/512 in §69.5), so querying all M costs O(λM). CONFIRMED.

**§69.3 final separating batch.** Pairs at distance > D_i/2 differ in S_{i+1} on > 3D_i/8 > D_i/4.
Start-of-phase family: ≤ 1 + e^{λD_i}/(2h) ≤ e^{λD_i} (nontrivial ⇒ e^{λD_i} ≥ 2h). Pairs ≤ e^{2λD_i}.
Miss probability for a uniform subset of size ⌈12λ|S_{i+1}|⌉ is ≤ e^{−12λ·D_i/4} = e^{−3λD_i} (0 when
capped). Expected misses < 1, so a separating batch exists; it is fixed before answers. Then diameter
≤ D_{i+1}. h = 1 + ⌊log₂(M/Δ)⌋ gives 2^h > M/Δ, so D_h < Δ and F is a singleton. CONFIRMED.

**(266), witness hypotheses.** Round trip x_{j,t} → y → x_{j,t}: both endpoints are in F after layer j's
phase-t sample (x chosen after sampling, no queries in the loop), so D misses all layer-j samples
through t. Connecting step x_{j,t} → x_{j,t+1} with deadline t: both endpoints are consistent with all
answers through phase t. CONFIRMED.

**(266), lengths.** Connecting step ≤ D_t (both in the phase-t start family, diameter ≤ D_t); Σ_{t≥j} D_t
≤ 2D_j. Round trip ≤ 2D_t, and the trip adds > ε_jD_t positions that were not in S_{j+1}, so its length
is < 2·(added)/ε_j; total trip length < 2W/ε_j. Each added position at phase t lies in D_e ∩ S_t (layer j
has processed all of current S_j by then), so W ≤ |∪_e(D_e ∩ S_{i_e})|. Walk length ≤ 2M + h within the
cap h(2M+2). CONFIRMED, subject to the reading in defect W1 below.

**(266), algebra.** q_jW ≤ λD_j + λ(2D_j + 2W/ε_j) with q_j = 8λ/ε_j gives 6λW/ε_j ≤ 3λD_j, so
W ≤ ε_jD_j/2 ≤ D_j. CONFIRMED (W ≤ ε_jD_j/2 is stronger than the displayed (266)).

**§69.4 total cost.** Layer 0: ≤ q_0M + h. Layer j ≥ 1: input ≤ |S_j| ≤ D_{j−1} by (266) for layer j−1
(which is unsaturated whenever layer j runs), cost ≤ q_jD_{j−1} + h. Σ_j (8λ/ε_j)D_{j−1} = O(λM) with
an absolute constant (≈ 5.6·10³ λM; 1.1·10⁴ λM with §69.5's q_j). The saturated layer costs
|S_{j*}| ≤ D_{j*−1} ≤ q_{j*}D_{j*−1}, inside the same sum. Final batches ≤ h + 12λΣD_i ≤ h + 24λM.
Total O(λM + h²). Batches: phase i uses ≤ i+2 batches, so O(h²) rounds. CONFIRMED.

**§69.5 h-removal.** Restricting to nondecreasing deadlines (the witness has them): schedules
C(s+T−1,T−1) ≤ 2^{s+T−1} ≤ 2^{s+h−j}, T = h−j (checked for s < 60, T < 40). With λ → 2λ,
Σ_{y≠x} e^{−2λd} ≤ (Σ e^{−λd})² ≤ 1/4, so per-root weight ≤ Σ_s 2^s·4^{−s} = 1 after the 2^{−(h−j)}
prefactor. Extra term (h−j)log 2. Since 2^{h−1} ≤ M/Δ, D_j ≥ Δ2^{h−1−j}, so λD_j ≥ 2^{h−j−1}log 2
≥ (h−j)log 2. Start cost: 1 + e^{λD_j}/2 ≤ e^{λD_j} once e^{λD_j} ≥ 2 (closest pair). Right side
2λ(2D_j + 2W/ε_j) + λD_j + λD_j = 6λD_j + 4λW/ε_j; with q_j = 16λ/ε_j, 12λW/ε_j ≤ 6λD_j, W ≤ ε_jD_j/2.
Final batch uses only (267). h² = O(Mλ) since Mλ ≥ (M/Δ)log 2 ≥ log 2 and h ≤ 1 + log₂(Mλ/log 2).
CONFIRMED.

**Claim C.** λ = (C+1)/log n gives Σ ≤ n²e^{−n/log n} (verified in Stage 1). This is ≤ 1/(2h),
h = 1 + ⌊log₂ n⌋, for every n ≥ 34 (computed for n ≤ 2·10⁵; the left side is decreasing beyond),
independent of C; smaller orders are queried in full. Cost O((C+1)n²/log n); rounds O(h²) = O(log² n).
CONFIRMED conditional on Theorem LC.

**Claim D.** Hypothesis is literally (267) with λ = −log(1−p); conclusion is Claim B; "same order"
holds for p bounded away from 1, in particular vanishing p. The text's caveat that a bound on the
probability of ambiguity alone is a different hypothesis is correct. CONFIRMED.

**§69.5 lower-bound remark.** log₂|C| ≤ depth is correct. The figure (1/4+o(1))nk² rests on
construction (241), not in the packet. UNVERIFIABLE here; secondary.

**§69.5 prediction remark.** Refers to Corollary 1.5 and a "sign center" proof not in the packet.
UNVERIFIABLE here; secondary.

## Defects

- **W1 (IMPRECISE, cosmetic).** Loop (265): "While some y ∈ F satisfies (265), add all these fresh
  coordinates." The count "each trip adds more than ε_jD_t distinct fresh positions" needs one y per
  iteration, with freshness rechecked after each addition. If several triggering y were processed at
  once, their fresh sets could overlap and a trip could add fewer than ε_jD_t new positions. The text
  ("each iteration adds at least one position", one trip per triggering y) supports the one-at-a-time
  reading, under which the proof is correct. Suggest: "pick one such y, add its fresh coordinates,
  repeat."
- **W2 (IMPRECISE, cosmetic).** (266) is displayed as |S_{j+1}| ≤ D_j, but the proof gives the
  stronger W ≤ ε_jD_j/2. Only ≤ D_j is used. Harmless.
- **W3 (IMPRECISE, cosmetic).** §69.2 uses S_i for the union of blocks of one layer's copy, while §69.3
  uses S_j for layer sets. The text flags the clash; a different letter would help.
- **W4 (IMPRECISE, cosmetic).** The saturated-case sentence says the phase ends "at diameter at most
  D_i/2"; the argument gives < D_i/8. Correct as stated.
- **W5 (UNVERIFIABLE, cosmetic).** The two closing remarks in §69.5 (lower bound via (241);
  prediction via Corollary 1.5) depend on material outside the extract.

No WRONG, OVERCLAIM or GAP found on the load-bearing chain.

## Per-claim table

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| (264) weights | walk weight sum ≤ 1 incl. deadlines | CONFIRMED | (263)·h ≤ 1/2 per step | no |
| (264) factor | E[1·e^{q|U|}] ≤ 1, without replacement | CONFIRMED | hypergeometric bound; exact check | no |
| (264) adaptivity | averaging, adaptive future blocks, prefixes | CONFIRMED | potential over all walks fixed in advance | no |
| (264) mixture | roots cost log|F_start| | CONFIRMED | uniform root weights | no |
| (265) loop | per-pair bound 2ε_jD_i persists in phase | CONFIRMED / W1 | nesting; S_j fixed after layer j | no (cosmetic W1) |
| §69.3 outside | 2D_iΣε_j < D_i/8 | CONFIRMED | 0.1028 D_i | no |
| §69.3 saturated | q_j = 1 ends phase | CONFIRMED / W4 | first saturated index is fixed | no |
| §69.3-final-batch | separating batch exists | CONFIRMED | e^{2λD}·e^{−3λD} < 1 | no |
| §69.3 induction | D_h < Δ ⇒ exact | CONFIRMED | 2^h > M/Δ | no |
| (266) hypotheses | witness steps miss samples to deadline | CONFIRMED | endpoints in F after sampling | no |
| (266) lengths | connecting ≤ 2D_j; trips < 2W/ε_j | CONFIRMED | phase diameters; freshness | no |
| (266) algebra | W ≤ ε_jD_j/2 | CONFIRMED / W2 | 6λW/ε_j ≤ 3λD_j | no |
| §69.4 cost | O(λM + h²), O(h²) rounds | CONFIRMED | geometric sum, absolute constant | no |
| §69.5-h-removal | nondecreasing deadlines, 2λ, squares | CONFIRMED | stars and bars; λD_j ≥ (h−j)log2 | no |
| Claim A | (263) ⇒ O(Mλ + h²) | CONFIRMED | §69.2–69.4 | no |
| Claim B | (267) ⇒ O(Mλ) | CONFIRMED | §69.5 | no |
| Claim C λ | λ = (C+1)/log n, n² e^{−n/log n}, O(log² n) rounds | CONFIRMED (conditional on LC) | threshold n ≥ 34 | no |
| Claim D | union-bound rate ⇒ deterministic adaptive | CONFIRMED | (1−p)^d = e^{−λd} | no |
| §69.5 lower bound | (1/4+o(1))nk² at n = 2^k | UNVERIFIABLE | needs (241) | no (secondary) |
| §69.5 prediction | Cor. 1.5 with cost b log 2 | UNVERIFIABLE | needs Cor. 1.5 | no (secondary) |

## Coverage

Load-bearing steps: 15 (the four (264) items, (265) loop, outside bound, saturated case, final batch,
diameter induction, three (266) items, total cost, h-removal, Claim C threshold). All 15 reached and
checked by hand; the elementary inequalities were also checked numerically. Not reached: the two
secondary remarks (W5), and any independent check of Theorem LC and Lemma D (taken as given). No
executable implementation of the tree was run: the averaging step ranges over all walks and is not
feasible beyond trivial codes; Stage 1 brute force (max depth/(Mλ*) = 0.866) is consistent with the
theorem but is not evidence for its constant.

```
STAGE: PROOF-AUDIT
VERDICT: VERIFIED
CLAIM: Claims A and B as stated in packet-statement.md: for a binary code with |C| ≥ 2, (263) gives a deterministic zero-error adaptive decision tree of worst-case cost O(Mλ + h²), and (267) gives cost O(Mλ), absolute constants, in O(h²) adaptive rounds; Claim C (O(n²/log n) entry queries on every branch, O(log² n) batches, all n) conditional on Theorem LC and Lemma D; Claim D as an exact restatement of Claim B with λ = −log(1−p).
EVIDENCE: Hand check of every load-bearing step of §69.2-§69.5 (walk-weight potential with deadlines, hypergeometric miss bound, averaging, root mixture, loop (265), outside bound 0.1028 D_i < D_i/8, final separating batch, diameter induction, witness walk for (266), algebra W ≤ ε_jD_j/2, geometric cost sum, nondecreasing-deadline count and sum-of-squares step). Numerical checks: hypergeometric bound (b<80), stars and bars (s<60, T<40), Σε_j, 2^{k-1} ≥ k, Claim C threshold n ≥ 34. Stage 1: no counterexample among ~430 small codes, max depth/(Mλ*) = 0.866.
COVERAGE: 15/15 load-bearing steps; secondary §69.5 remarks (lower bound via (241), prediction via Cor. 1.5) not verifiable from the extract.
DEPENDENCIES: Theorem LC and Lemma D (Claim C only), taken as given.
ERRATA: W1 loop wording should say one triggering y per iteration (cosmetic); W2 (266) can be stated as W ≤ ε_jD_j/2; W3 S-notation clash between §69.2 and §69.3; W4 saturated case gives < D_i/8; W5 two secondary remarks unverifiable here. Stage 1 initial.md has one garbled clause in §3 (no effect on conclusions).
EXPOSURE: packet-statement.md, then proof.md; grep of paper/main.tex; no other audit files opened.
RESOURCES: < 15 CPU-seconds total, one core, venv Python only.
```
