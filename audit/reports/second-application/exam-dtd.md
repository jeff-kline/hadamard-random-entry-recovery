# Cold exam: DT_d corollary of Theorem A (adaptive identification)

Examiner: cold, Opus 5.5. Stage 1 written before reading lane-A.md.

Notation. ℓ = 2^n. For functions F, g on {0,1}^n, δ(F,g) = Pr_x[F(x) ≠ g(x)], so the
Hamming distance of truth tables is ℓ·δ. Write B_d = 2(6n)^d and
N_d(F,k) = #{g ∈ DT_d (as functions) : δ(F,g) < ((k+1)/2)·2^{-d}}.

## Stage 1 (independent reconstruction)

### Step 1: distance

- Degree. A depth-d tree computes g = Σ_{leaves L with value 1} Π_{literals on path to L},
  summed over F_2. The paths are mutually exclusive (each input reaches exactly one leaf), so
  the F_2 sum equals the OR equals g. Each product has at most d literals, and each literal
  x_i or 1+x_i has degree 1, so deg_{F2} g ≤ d. NOT-BROKEN.
- Distance. f ⊕ g is a nonzero polynomial of degree ≤ d (deg ≤ min(d,n)), so its weight is at
  least 2^{n-min(d,n)} ≥ 2^{n-d} (Reed–Muller minimum distance). Holds for every d ≥ 0 on any
  number m of variables: relative distance ≥ 2^{-min(d,m)} ≥ 2^{-d}.
- Attained. For 1 ≤ d ≤ n, f = x_1 ∧ ... ∧ x_d (a depth-d path tree) and g = 0 lie in DT_d
  and differ on exactly 2^{n-d} points. So Δ = 2^{n-d} exactly, and |X| ≥ 2.

### Step 2: counting lemma, my proof

Claim: N_d(F,k) ≤ B_d^k for all F, all n ≥ 1, d ≥ 0, k ≥ 0 (B_0 = 2).

(a) k = 0, any d. Two members g, g' of the ball satisfy δ(g,g') < 2·(1/2)·2^{-d} = 2^{-d},
contradicting step 1 unless g = g'. So N_d(F,0) ≤ 1. This is needed: the recursion below
gives only 2 + n at k = 0, so the k = 0 case must be handled by distance, not by induction.

(b) d = 0. DT_0 = {0,1}. δ(F,0) + δ(F,1) = 1, so at k = 0 at most one constant is within
1/2 (covered by (a)); for k ≥ 1, N_0 ≤ 2 = B_0^k. OK.

(c) d ≥ 1, k ≥ 1. Every g ∈ DT_d is a constant or has a depth-d tree with root x_i; then
g = (x_i ? g_1 : g_0), where g_b = g|_{x_i=b} is a function on the (n−1)-subcube computed by
a depth-(d−1) tree. Map g ↦ (i, g_0, g_1) for one chosen root i; given i this is injective.
This counts FUNCTIONS (overcounting via several representations only helps an upper bound).
With e_b = δ(F|_{x_i=b}, g_b): δ(F,g) = (e_0+e_1)/2, and the hypothesis reads
u_0 + u_1 < k+1 where u_b = 2^d e_b. Set k_b = ⌊u_b⌋. Then u_b < k_b + 1, i.e.
e_b < (k_b+1)·2^{-d} = ((k_b+1)/2)·2^{-(d-1)}, which is exactly the depth-(d−1) threshold
with parameter k_b; and k_0 + k_1 ≤ ⌊u_0+u_1⌋ ≤ k. So the split is valid and

  N_d(F,k) ≤ 2 + Σ_{i=1}^n Σ_{k_0+k_1 ≤ k} N_{d-1}(F_0^i,k_0) N_{d-1}(F_1^i,k_1).

Restriction interacts correctly with depth (a depth-d tree with root x_i has depth-(d−1)
subtrees) and with the threshold (one factor 2 from averaging the halves exactly matches the
factor 2 in 2^{-(d-1)} vs 2^{-d}). The bound B_{d-1} for n−1 variables is ≤ the one for n.

Induction (B := B_{d-1} ≥ 2): Σ_{k_0+k_1≤k} B^{k_0+k_1} = Σ_{m=0}^k (m+1)B^m ≤ (k+1)B^k·B/(B−1)
≤ 2(k+1)B^k. So N_d(F,k) ≤ 2 + 2n(k+1)B^k. Need ≤ (6n)^k B^k = B_d^k:
k = 1: 2 + 4nB ≤ 6nB ⇔ 1 ≤ nB, true. k ≥ 2: (6n)^k − 2n(k+1) ≥ 36n^2 − 6n ≥ 30 and
B^k ≥ 4 > 2. True.

The counting lemma is TRUE as stated (constant 6 is generous; this proof would give
roughly (2n+ε)·B per level for large k, i.e. B_d ≈ c(3n)^d is also attainable).
I checked: functions vs trees (handled, injection into triples); base k = 0 (needs the
distance argument, not the recursion); base depth 0 (OK); thresholds under restriction (exact);
k_0 + k_1 ≤ k (valid via floors).

### Step 3: assembly

Fix f ∈ DT_d. For g ≠ f put g in shell k if δ(f,g) ∈ [(k/2)2^{-d}, ((k+1)/2)2^{-d}).
Shells k = 0, 1 are empty (δ < 2^{-d} forces g = f). Shell k has at most N_d(f,k) ≤ B_d^k
members, and each contributes (1−p)^{ℓδ} ≤ exp(−p·ℓ·k·2^{-d-1}). With M = p·2^{n-d-1} and
q = B_d e^{-M}:

  Σ_{g≠f} (1−p)^{d(f,g)} ≤ Σ_{k≥2} q^k = q^2/(1−q) ≤ 1/2 when q ≤ 1/2.

q ≤ 1/2 ⇔ M ≥ ln(2B_d) = ln 4 + d ln(6n). So the hypothesis of Theorem A holds with

  p* = 2^{d+1-n}·(d·ln(6n) + ln 4),     p*·ℓ = 2^{d+1}(d ln(6n) + ln 4).

Mild condition p* ≤ 1: 2^{n-d-1} ≥ d ln(6n) + ln 4, i.e. n − d ≥ 1 + log_2(d ln 6n + ln 4).
This fails when d is within about log_2(d log n) of n; there the claim is not delivered by
this route (but then O(d 2^d log n) ≥ 2^n anyway, i.e. the trivial algorithm "query all"
already meets the bound up to constants, see below). For n ≥ 2, d ln(6n) + ln 4 ≤ C·d·log n
with C absolute (ln 12/ln 2 + 2 < 6 for natural log ratio), so p* = c·2^{d−n}·d·log n with
c absolute. NOT-BROKEN. Note n = 1 makes log n = 0, so "n ≥ 2" belongs in the statement.

Conclusion from Theorem A: queries ≤ K p* ℓ = 2K·2^d(d ln(6n) + ln 4) = O(d 2^d log n);
rounds ≤ (h+1)^2 with h = 1 + ⌊log_2(ℓ/Δ)⌋ = 1 + ⌊log_2 2^d⌋ = d + 1, so (d+2)^2. Queries
of truth-table coordinates are membership queries; the strategy is deterministic and adaptive.

Edge case p* > 1. When p* > 1 one can query all 2^n points with one round; then
2^n < 2^{d+1}(d ln 6n + ln 4) = O(d 2^d log n), so the stated query bound still holds for
all 1 ≤ d ≤ n, n ≥ 2, with 1 round. So the "mild condition" is needed only for the
"via Theorem A" phrasing, not for the final query/round statement.

### Comparison with known bounds

- Information lower bound: log_2|DT_d| = Θ(2^d log n) (upper: ≤ (2n+2)^{2^d}-ish trees;
  lower: e.g. complete depth-d trees with distinct variables on each root-to-leaf path give
  n^{Ω(2^d)} distinct functions when d ≪ n). Any exact learner needs ≥ log_2|DT_d| queries.
- O(d·2^d log n) for OPT_AD sits between Ω(2^d log n) and the quoted O(d·2^{2d} log n); it does
  not contradict the lower bound and is within a factor d of the information bound. It would
  improve the quoted adaptive upper bound by a factor 2^d. I did not check whether a bound of
  this order already appears elsewhere in the literature (no web access per brief); that is a
  novelty question, not a correctness question.

### Small cases (computation)



Scripts (scratch, not part of the repo): enumerate DT_d recursively as
DT_d = {0,1} ∪ {(x_i ∧ a) ∨ (¬x_i ∧ b) : a, b ∈ DT_{d-1}} on 2^n-bit truth tables, dedup.
Sizes (functions): |DT_1| = 2n+2 (checked n ≤ 6); |DT_2| = 16, 62, 166, 352, 644 for n = 2..6;
|DT_3| = 256, 8406, 98292, 595284 for n = 3..6 (n = 2 with d = 2 and n = 3 with d = 3 give all
16 and all 256 functions, a sanity check). Single core, longest job 12 s.

Around DT_d centers (all centers when |DT_d| ≤ 10^4; else 300 random centers plus f = 0):

| n | d | |DT_d| | Δ found | 2^{n−d} | p_min (exact for hyp. of Thm A) | p_min·ℓ | p*·ℓ (formula) |
|---|---|---|---|---|---|---|---|
| 2 | 1 | 6 | 2 | 2 | 0.652 | 2.61 | 15.5 |
| 3 | 1 | 8 | 4 | 4 | 0.465 | 3.72 | 17.1 |
| 4 | 1 | 10 | 8 | 8 | 0.294 | 4.70 | 18.3 |
| 5 | 1 | 12 | 16 | 16 | 0.171 | 5.47 | 19.1 |
| 6 | 1 | 14 | 32 | 32 | 0.095 | 6.06 | 19.9 |
| 3 | 2 | 62 | 2 | 2 | 0.828 | 6.62 | 57.3 |
| 4 | 2 | 166 | 4 | 4 | 0.660 | 10.55 | 61.9 |
| 5 | 2 | 352 | 8 | 8 | 0.457 | 14.61 | 65.5 |
| 6 | 2 | 644 | 16 | 16 | 0.283 | 18.10 | 68.4 |
| 4 | 3 | 8406 | 2 | 2 | 0.915 | 14.63 | 174.7 |
| 5 | 3 | 98292 | 4 | 4 | 0.748* | 23.9* | 185.4 |
| 6 | 3 | 595284 | 8 | 8 | 0.529* | 33.8* | 194.2 |

(* sampled centers: a lower bound on the true p_min; Δ there is also from the sample, but
equals the proven value.) Here p_min is the least p with max_f Σ_{g≠f}(1−p)^{d(f,g)} ≤ 1/2,
found by bisection on exact distance histograms. p* = 2^{d+1−n}(d ln 6n + ln 4) exceeds 1 at
all these sizes (the "mild condition" fails at small n), but p_min·ℓ ≤ p*·ℓ everywhere, with
slack factor 3 to 6, and p_min·ℓ grows slowly in n at fixed d (d = 1: 2.6 → 6.1 as n = 2 → 6,
consistent with Θ(log n)).

Ball counts max_f N_d(f,k), f ∈ DT_d (k = 0, 1, 2, 3, ...):
- d = 1, n = 6: 1, 1, 13, 13, 14 (B_1 = 72).
- d = 2, n = 6: 1, 1, 101, 177, 607, 611, 643, ... (B_2 = 2592; B_2^2 = 6.7·10^6).
- d = 3, n = 6 (sampled): 1, 1, 177, 961, 8463, 35123, ... (B_3 = 93312).
Around arbitrary F, exhaustive over all 2^16 F at n = 4:
- d = 1: 1, 5, 10, 10, 10;  d = 2: 1, 10, 37, 83, 166, ...;
- d = 3: 1, 9, 65, 210, 685, 1431, 2781, 4203, 8406, ... (B_3 = 27648).
n = 5, hill-climbing over F (heuristic, lower bounds only): d = 3: 1, 9, 101, 690, 3520.
Every observed count is ≤ B_d^k, by orders of magnitude for k ≥ 2. The k = 0 value is
always 1 (the distance argument), and k = 1 around an arbitrary F reaches about 2n+O(1),
which shows the k = 0 / k = 1 distinction is real and that B_d cannot be smaller than about
2n (inference from these counts; I did not determine the optimal per-level growth).

No counterexample found.

### Stage 1 verdict: NOT-BROKEN

Steps 1–3 reconstruct independently. The counting lemma is true with the stated constant
(proof above), and the assembly gives the explicit p* = 2^{d+1−n}(d ln(6n) + ln 4), hence
O(d·2^d log n) queries in ≤ (d+2)^2 rounds for n ≥ 2. Required riders: n ≥ 2 (for log n > 0)
and p* ≤ 1, i.e. n − d ≥ 1 + log_2(d ln 6n + ln 4); outside that range the trivial
one-round "query everything" algorithm already meets the query bound. Consistent with the
quoted Ω(2^d log n) lower bound and with log_2|DT_d| = Θ(2^d log n).

## Stage 2 (audit of lane-A.md, read after Stage 1 was written)

### Distance (lane-A step 1)
Same argument as Stage 1. VERIFIED. (lane-A does not exhibit a pair attaining 2^{n−d};
x_1∧…∧x_d vs 0 does, so Δ = 2^{n−d} exactly; only Δ ≥ 2^{n−d} matters for (2) anyway, and
the round count uses ℓ/Δ ≤ 2^d, which is monotone in the right direction.)

### Counting lemma (lane-A step 2), line by line
- "a_r(0) ≤ 1, since two such g are closer than 2^{-r}": correct; on a subcube with m
  variables the relative distance between distinct DT_r functions is ≥ 2^{-min(r,m)} ≥ 2^{-r},
  so this also holds inside the recursion. VERIFIED.
- "a_0(k) ≤ 2": correct. VERIFIED.
- "μ_0 + μ_1 < (k+1)2^{-r}": correct with μ_b the conditional (subcube) measure, since
  μ(F≠g) = (μ_0+μ_1)/2. VERIFIED.
- "rounding each t_b = μ_b 2^{r−1} to a half-integer": terse but correct. The precise rule is
  k_b = ⌊2^r μ_b⌋ = ⌊2 t_b⌋; then μ_b < (k_b+1)2^{-r} = ((k_b+1)/2)2^{-(r−1)} (the depth-(r−1)
  threshold) and k_0 + k_1 ≤ ⌊2^r(μ_0+μ_1)⌋ ≤ k. Suggest writing it this way in any write-up.
- Recursion a_r(k) ≤ 2 + n Σ_{k0+k1≤k} a_{r−1}(k0)a_{r−1}(k1): correct for k ≥ 1; counts
  functions via an injection g ↦ (root i, g_0, g_1) for one chosen representation; the
  constants account for the 2. VERIFIED. (Uses that a_{r−1} for n−1 variables ≤ the bound for n.)
- "the sum is ≤ 2(k+1)Q^k": needs Q ≥ 2; holds since Q_0 = 2 and Q_r increases. VERIFIED.
- "a_r(k) ≤ 3n(k+1)Q^k": needs 2 ≤ n(k+1)Q^k, true for k ≥ 1. VERIFIED.
- "≤ (6nQ)^k": needs 3n(k+1) ≤ (6n)^k for k ≥ 1; k = 1 is equality, k ≥ 2 holds since
  6^k ≥ 3(k+1). VERIFIED. Hence a_d(k) ≤ (2(6n)^d)^k. Matches my independent proof.

### Assembly (lane-A step 3), line by line
- Shells μ ∈ [m2^{-d}, (m+1)2^{-d}), m ≥ 1: covers all g ≠ f (μ ≥ 2^{-d}). Members ≤ a_d(2m+1)
  because ((2m+2)/2)2^{-d} = (m+1)2^{-d}. VERIFIED.
- Weight (1−p)^{ℓμ} ≤ e^{−p ℓ m 2^{-d}} = e^{−mL}, L = p2^{n−d}. VERIFIED.
- Σ_m Q^{2m+1}e^{−mL} = Q·x/(1−x), x = Q^2 e^{−L}. "≤ 2Q^3 e^{−L}" needs x ≤ 1/2; under
  L ≥ 3 ln Q + ln 4 one has x ≤ 1/(4Q) ≤ 1/8. Then 2Q^3 e^{−L} ≤ 1/2. VERIFIED.
- 3 ln Q_d + ln 4 = 3d ln(6n) + 3 ln 2 + ln 4 = 3d ln(6n) + ln 32. VERIFIED. So
  p = 2^{d−n}(3d ln(6n) + ln 32), pℓ = 2^d(3d ln(6n) + ln 32).
- "If this p exceeds 1, then 2^n is already below the bound and (2) holds at p = 1": correct;
  at p = 1 every term (1−1)^{d(x,y)} with d ≥ 1 is 0. Querying all 2^n points is also a
  1-round strategy. VERIFIED.
- Constant: my Stage 1 assembly (half-shells k ≥ 2, ratio q = Q e^{−M}) gives the smaller
  p*ℓ = 2^{d+1}(d ln(6n) + ln 4) = 2^d(2d ln(6n) + ln 16). Both are valid.
- Rounds: ℓ/Δ = 2^d (for d ≤ n), h = d+1, (d+2)^2. For d > n, Δ = 1, h = n+1 ≤ d+1, so
  "for all n and d" with ≤ (d+2)^2 rounds is also fine. VERIFIED.

### Calibration (lane-A step 4)
Independently reproduced: n = 6, |DT_2| = 644 and minimal pℓ = 18.10 match my enumeration
exactly. |DT_2(8)| = 1642 matches the cubic fit through my counts 16, 62, 166, 352, 644
(third difference constant 24 gives 1066, 1642 at n = 7, 8); I did not recompute n = 8 pℓ.
My Stage 1 data add d = 1 (n ≤ 6) and d = 3 (n = 4 exhaustive, n = 5, 6 sampled): lemma holds
with large slack, p_min ≤ formula p throughout.

### Items outside the claim, noted
- Structural screen line 7, "(2) forces pΔ ≥ ln(2N_Δ(x))": as written this is not implied for
  p near 1. (2) gives Δ·(−ln(1−p)) ≥ ln(2N_Δ), and −ln(1−p) can far exceed p (p = 1 satisfies
  (2) for every X). Correct form: −Δ ln(1−p) ≥ ln(2N_Δ), hence pΔ ≥ (1−p) ln(2N_Δ). It does not
  affect the DT_d claim. The companion "pℓ ≥ (log_2|X|)/2" was not checked.
- Not checked (no web access, outside the brief): the literature statements (survey Thm 8,
  Open Problem 6.1, BHZ 2019 quotes), novelty, the byproduct ETD(DT_d) ≤ 8pℓ and the claimed
  Ω(2^d log n) ETD lower bound, and the value K ≤ 1250 (taken from Theorem A as given).
- Statement hygiene: the O(d 2^d log n) form needs n ≥ 2 (log 1 = 0); the explicit form with
  ln(6n) is fine for all n ≥ 1.
- The result is information-theoretic (query complexity, no running-time claim); lane-A says so.

### Stage 2 verdict: VERIFIED
The counting lemma and the assembly in lane-A are correct as written. No gap; one terse step
(the half-integer rounding) should be stated as k_b = ⌊2^r μ_b⌋.

```
STAGE 1: NOT-BROKEN   STAGE 2: VERIFIED
CLAIM: For all n ≥ 1 and d ≥ 1, DT_d (depth-≤d decision trees on n variables) is exactly
identifiable by a deterministic adaptive membership-query strategy with at most
min(2^n, K·2^{d+1}(d ln(6n) + ln 4)) queries (lane-A's weaker constant
K·2^d(3d ln(6n) + ln 32) also holds) in at most (d+2)^2 rounds, K the constant of Theorem A.
Equivalently OPT_AD(DT_d) = O(d·2^d·log n) for n ≥ 2. Theorem A applies with
p = min(1, 2^{d+1−n}(d ln(6n) + ln 4)). Consistent with Ω(2^d log n); novelty relative to
the literature not examined here.
```
