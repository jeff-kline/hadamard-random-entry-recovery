# Audit r1, axis B: Sections 4 and 5 (Theorem 4.1, Remark 4.2, Lemma 5.1, Proposition 5.2, proof of Theorem 1.1)

Auditor: cold adversarial auditor, axis B. Target: main.tex / main.pdf (frozen). Numbering is that of the compiled
PDF (Lemma 2.2 ball, 2.3 potential, 2.4 quotient, 2.5 fibres, Definition 2.6 cheap, Lemma 2.7 cheap projections,
Lemma 2.9 rank, Lemma 2.10 anchor count, Proposition 3.1 one level; equations (1) main, (2) one-level, (4) stage).
Proposition 3.1 and the Section 2 lemmas are treated as black boxes; only their hypotheses were checked at each use.
Numerical checks: a small script run with the venv interpreter (results quoted where used).

## 0. Independent reconstruction (written before reading the manuscript proofs)

- Row bound. Trivial if u < m^{9/10}: each row has at most (em)^u choices, t <= m rows. Otherwise run Blackthorn's
  anchor/catalogue scheme, but pay each anchor by an index into a candidate list whose log size per changed entry
  H_1 is O(1) instead of the location cost log(em/u). H_1 comes from the one-level inequality iterated from the
  densest sums k_s (where Lemma 2.2 counts sums at cost O(R^{-2}(a_s+log R))) down to k = 1; the product of the factors
  (1+C a_i^{-1/3}) must be bounded, which needs a_i to decay geometrically down to a threshold T. Because each stage's
  H_1 bound is proved from scratch from its own opening lists, lists need not be nested across stages; what is needed is
  only that each new anchor's true row lie in the list used to index it, i.e. in the previous stage's terminal list.
  Expected cost: sum over stages of (#anchors at stage t') * u * eta(previous stage), with #anchors ~ m t'/log m and
  t' eta(t'/2) summable; closing full rounds at doubling scales from ~A_0 pay at most nu_m + u A_0/R^2 per anchor.
- Lemma 5.1: changed row difference x lies in the span of the r changed original rows; that projector has diagonal
  r/n; ||x||_inf = 2 gives |supp x| >= n/r.
- Prop 5.2: for a row with <= T changes, b_j = <y_j,x> is computable from y_j and h_i and E[b_J Y_{Jc}] = x_c by
  Y^T Y = nI; s ~ T L samples give error e^{-10L} by Bernstein; transposed rule finishes heavy rows.
- Theorem 1.1: sparse range from Prop 5.2 (sqrt(delta) L^2 <= (loglog n)^2/log^2 n for delta <= log^{-4} n);
  dense range by alternating halving of row/column blocks with full-distance sorting so caps are charged to disjoint
  index intervals.

The manuscript follows exactly this structure. Findings below.

## 1. Per-claim table

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| Thm 4.1 trivial u<m^{9/10} | (sum_{s<=u} C(m,s))^t <= exp(m^{19/10} log(em)) | CONFIRMED | For u>=1, sum <= (em/u)^u <= (em)^u; u<1 gives 1; t<=m. u=0 gives |A|<=1. m^{19/10}log(em) <= C m^{39/20}. Bounded m: |A| <= 2^{m^2}. | no |
| Thm 4.1 A_0,B_0 | A_0 in [1, 1+log m/10] | CONFIRMED | u in [m^{9/10}, m]. | no |
| Thm 4.1 stages | t' dyadic from 2^{-ceil log2 A0} to 2^{ceil log2 B0}; t'<=2B_0; first t' in (1/(2A_0), 1/A_0] | CONFIRMED | 2^{ceil log2 x} in [x,2x). A_0=1 gives first t'=1 (opening present); A_0=1 also gives B_0=1, so a single stage. | no |
| Thm 4.1 opening range | 2 <= R_0 = 2e^{t'/4} <= 2 log^2(3m) | CONFIRMED | t'>=1 gives R_0>2; t'<=2B_0 gives R_0 <= 2(eA_0)^{1/2} < 2(e(1+log m))^{1/2} <= 2log^2(3m) for m>=2 (2.14 vs 3.21 at m=2). | no |
| Thm 4.1 opening lists | true row in C_i at stage start | CONFIRMED | After a (R,delta_[m],1/2)-round every unanchored a_i is R_0-cheap on W_S = W_0 (point mass); for t'<1, C_i = K_i(S) contains a_i. | no |
| Thm 4.1 lists reset | lists not nested across stages | CONFIRMED (legitimate) | Each stage's bound (4) is proved from its own opening lists (densest-sums count + Prop 3.1 chain) and uses no earlier list. The code only needs that an anchor of stage 2t' is in the stage-t' terminal list (Thm 4.1 code row). Nesting would be harmless but is not needed. | no |
| Thm 4.1 t'<1 notation | W_0, U_0 for t'<1 | IMPRECISE | W_0 is defined only in the t'>=1 branch; for t'<1 it must be W_S at stage start. U_0={0} is set by fiat (it is not U_1(W_0), which can be nonzero), so Lemma 2.3(c) is not the reason for weak stability there; the text's "for t'<1 it is a sublattice of Z^m" is the correct reason. | cosmetic |
| Thm 4.1 levels recursion | a_{i+1} in [a_i/2, a_i/2+log2] <= (3/4)a_i | CONFIRMED | floor(x) >= x/2 for x>=1 gives log c_i in [a_i/2-log2, a_i/2]; 3/4 needs a_i >= 4log2 = 2.77, and a_i >= D_* >= a_0 >= 3. | no |
| Thm 4.1 depth | s = O(1+log A_0); sum_{i<s} a_i^{-p} <= T^{-p}/(1-(3/4)^p) | CONFIRMED | a_i >= (4/3)^{s-1-i} a_{s-1} >= (4/3)^{s-1-i} T; a_{s-1} <= (3/4)^{s-1} A_0. | no |
| Thm 4.1 Prop 3.1 hypotheses | every level satisfies Prop 3.1 | CONFIRMED | k_i >= 1; a = a_i >= T >= D_* >= a_0; u >= m^{9/10}; t <= m; Prop 3.1's c equals c_i so kc = k_{i+1}; lists C' from the previous level satisfy C'_i subset K_i(S'); level scales R = 2a_i^2 in [18, 2(1+log m/10)^2] subset [2, 2log^2(3m)]. k_s u = em e^{-a_s} <= m since a_s >= min(A_0, T/2) >= 1. | no |
| Thm 4.1 notation a_i | a_i, a_0 overloaded | IMPRECISE | In Section 4, a_i denotes level parameters while a_j denotes rows ("<x,a_j>=G_ij" in K_i(S)), a_0 is both the Prop 3.1 constant ("D_* >= a_0") and the level-0 value a_0 = A_0; in Section 5 a_i are sorted row distances. No mathematical error results, but "D_* >= a_0" is ambiguous on first read. | cosmetic |
| Thm 4.1 densest sums: fibres | labels/signs/zero positions cost k_s log(2t+2); U_0-values cost k_s nu_m; remaining members differ by Lambda(W_0 cap U_0^perp) | CONFIRMED | Per position: zero or (label, sign), <= 2t+1 options. Opening lists are R_0-cheap on W_0 and ||x||=sqrt m, so Lemma 2.7 applies (m>=m_0 for large m). Same label, same W_0^perp part (anchor equations), same U_0-part gives (x-x')/2 in Z^m cap W_0 cap U_0^perp. R_0-weak stability: Lemma 2.3(c) second claim. | no |
| Thm 4.1 densest sums: Lemma 2.2 | N=k_s u, h=m/(k_s u), A_*=2, D=R_0 | CONFIRMED | h>=1 (above), D>=1, rank <= m = hN; all members lie in the ball of radius sqrt(k_s u) about 0, hence in a ball of radius 2 sqrt(k_s u) about any member (A_*=1 about 0 would also do). Result c_1 (k_s u/R_0^2) log(3mR_0^2/(k_s u)) = c_1(k_s u/R_0^2)(a_s - 1 + log 3 + 2 log R_0) and 2log R_0 = 1.39 + t'/2, so (a_s+3+t') is a valid upper bound. t'<1: D=1, log(3h) = a_s - 0.90. | no |
| Thm 4.1 densest sums: final bound | H_{k_s} <= C_7(1+t'+t'^{-1/2})e^{-t'/4} using e^{-t'/4} >= (eA_0)^{-1/2} >= m^{-1/2} | IMPRECISE | Bound is true, but the stated last link is the wrong one: (nu_m+log(2t+2))/u <= C m^{-1/2} log^4(3m), which is NOT <= C m^{-1/2}; with only "e^{-t'/4} >= m^{-1/2}" one would get a log^4 m loss. What works is the middle term: (eA_0)^{-1/2} >= (e(1+log m))^{-1/2}, and m^{-1/2}log^4(3m)(e(1+log m))^{1/2} <= 621 for all m>=2 (numerical sup). Second term: t'>=1 gives a_s < D_* e^{t'/8}, c_1 R_0^{-2}(a_s+3+t') <= C(1+t')e^{-t'/4}; t'<1 gives a_s < D_* e^{1/8} t'^{-1/2}. Verified. | cosmetic |
| Thm 4.1 all levels: product | prod(1+C_2 a_i^{-1/3}) <= exp(C_8 T^{-1/3}) | CONFIRMED | From the depth sum with p=1/3, C_8 = C_2/(1-(3/4)^{1/3}). The chaining 1+H_{k_i}(after) <= (1+x)(1+H_{k_{i+1}}(before)) is exactly (2) rearranged. | no |
| Thm 4.1 T^{-1/3} | T^{-1/3} <= D_*^{-1/3} min(t'^{1/6}, e^{-t'/24}) | CONFIRMED | T >= D_* t'^{-1/2} and T >= D_* e^{t'/8}. | no |
| Thm 4.1 eq.(4) | H_1(C^{(t')}) <= eta(t') | CONFIRMED | H_1 <= H_{k_s} + (1+H_{k_s})(e^{C_8T^{-1/3}}-1) <= H_{k_s} + C(1+H_{k_s})T^{-1/3}. t'<1: H_{k_s} ~ t'^{-1/2}, cross term ~ t'^{-1/2} t'^{1/6} = t'^{-1/3}, absorbed in the (t'^{-1/2})e^{-t'/4} term (numerical max ratio to eta: 0.61). t'>=1: H_{k_s} = O(1), cross term O(e^{-t'/24}). s=0 (no levels) gives H_1 = H_{k_0} directly. The cross term is not written out in the text. | no |
| Thm 4.1 anchors per stage | <= C_10(m t'/log m + m^{9/10}) | CONFIRMED | Opening: log R_0 = log 2 + t'/4 <= C t' for t'>=1. Levels: C_2 m sum a_i^{-4}/log m <= C m T^{-4}/log m and T^{-4} <= D_*^{-4} min(t'^2, e^{-t'/2}) <= C t' for all t'>0 (t'^2 <= t' below 1, e^{-t'/2} <= t' above 1). | no |
| Thm 4.1 opening count vs Lemma 2.10 | opening adds <= m(10 log R_0/log m + 2m^{-1/10}) "by Lemma 2.10" | IMPRECISE | Lemma 2.10 with eps=1/2, E|J|=m gives 2m(10 log R_0/log m + 1/floor(m^{1/10})), a factor 2 more. The stated count is correct by the proof of Lemma 2.10 for a point mass (every addition is non-cheap on J=[m]), and 1/floor(m^{1/10}) <= 2m^{-1/10}. Same remark for the closing rounds. Absorbed in C_10; no effect. | cosmetic |
| Thm 4.1 closing scales | R'_j = 4A_0 2^j in [2, 2log^2(3m)] | CONFIRMED | R'_0 >= 4; R'_J < 2 log^2(3m) if J>=1; if J=0, 4A_0 <= 4+0.4 log m <= 2log^2(3m) for m>=2. J = O(log log m). | no |
| Thm 4.1 closing anchor counts | <= C(m(B_0+j+1)/log m + m^{9/10}) | CONFIRMED | log R'_j = log 4 + log A_0 + j log 2 <= C(B_0+j+1). | no |
| Thm 4.1 full list | log size <= nu_m + c_1(u/R'^2) log(3mR'^2/u), via W_S^perp + C_{R'}(W_S) + Lemma 2.4 | CONFIRMED | R^m = W_S^perp + U + (W_S cap U^perp) with U = U_{R'}(W_S) subset W_S. W_S^perp part fixed by Gram entries with anchors. F = {(x-h_i)/2}: integer, norm <= sqrt u, differences (x-x')/2 in W_S, r^2 = u in [1,m]: Lemma 2.4 hypotheses hold. Cheapness at R' holds for every member by definition, and for the true row because the round ended. | no |
| Thm 4.1 code: metadata | labels and round lengths O(m log(3m) + log^4(3m)) | CONFIRMED | Each row anchored once; number of rounds O((log log m)^2). | no |
| Thm 4.1 code: membership | every anchor of stage 2t' (opening and levels) and of the first closing round lies in the preceding stage's terminal list; closing-round anchors lie in the previous round's full list | CONFIRMED | Such a row was unanchored at the end of the preceding stage/round; the true row stays in the lists through each level by Prop 3.1 ("a_i in C'_i whenever a_i in C_i") and starts in the opening list. | no |
| Thm 4.1 code: decodability | laws, lists computable from decoded anchors; injective | CONFIRMED | Stage/level schedule depends only on (m,u). Prop 3.1's law depends on (m,G,(h_i),u,S,(a_j)_{j in S},C,k), all known in decoding order; terminal lists of stage t' depend on anchors through stage t', which are decoded before stage-2t' anchors. | no |
| Thm 4.1 cost: first stage | <= C(mu/log m + m^{19/10}log m), including A_0=1 | CONFIRMED | Count C_10(m t'/log m + m^{9/10}) with t' <= 1/A_0, each anchor <= uA_0 ((em/u)^u balls, valid for real u in [1,m]). A_0=1: t'=1, opening present, still t' <= 1/A_0. | no |
| Thm 4.1 cost: later stages | sum t' eta(t'/2) bounded; sum_{t'>=1/(2A_0)} eta(t'/2) <= C A_0^{1/2} | CONFIRMED | Numerically: sum over all dyadic t' of t' eta(t'/2) = 137 (C_9=1); sum eta(t'/2)/A_0^{1/2} decreasing from 20 (A_0=1) to 5.6 (A_0=1e8). Analytically: t'^{-1/2} term geometric, other terms O(log A_0). | no |
| WL change 3 | m^{9/10} terms summed to m^{9/10} u log^{1/2} m | CONFIRMED | m^{9/10} u eta(t'/2) summed <= C m^{9/10} u A_0^{1/2} <= C m^{9/10} u log^{1/2} m (A_0 <= log m for m >= 3); the "+1" index-rounding terms give C(m B_0/log m + m^{9/10} log log m) <= C m. Total <= C m^{19/10} log^{1/2} m <= C m^{39/20}. | no |
| Thm 4.1 first closing round | cost C(mB_0/log m + m^{9/10})(u eta(t'_max)+1), B_0 eta(t'_max) bounded | CONFIRMED | t'_max = 2^{ceil log2 B_0} >= B_0, so B_0 eta(t'_max) <= t'_max eta(t'_max), bounded for t' >= 1. | no |
| WL change 5 / Thm 4.1 later closing rounds | per-anchor index cost nu_m + 1 + c_1 u (A_0+2+2j)/(16 A_0^2 4^j) | IMPRECISE | Exact value: log(3mR'^2_j/u) = A_0 + log 3 - 1 + log 16 + 2 log A_0 + 2j log 2 = A_0 + 2.87 + 2 log A_0 + 1.39 j, which exceeds A_0+2+2j (e.g. 3.87 vs 3 at A_0=1, j=0; numerical sup of the ratio 1.61). It is <= 2(A_0+2+2j) since 2 log A_0 <= A_0, so the display holds with the outer C >= 2; the notes' form nu_m + C(1+u(A_0+j)/(A_0^2 4^j)) is matched up to constants. | cosmetic |
| Thm 4.1 closing sum | summing over j with B_0 <= A_0 gives C(mu/log m + m nu_m + m^{19/10}) | CONFIRMED | Main term (mu/log m) sum_j (B_0+j+2)(A_0+2+2j)/(A_0^2 4^j) <= C mu/log m since B_0 <= A_0, A_0 >= 1. nu_m terms: m nu_m (log log m)^2/log m + m^{9/10} nu_m log log m. m^{9/10} times the u-term sums to <= C m^{19/10}. | no |
| Thm 4.1 final rows | <= m(nu_m+1+c_1(u/R'^2_J)(A_0+1+2log R'_J)) <= C(m nu_m + mu/log^3(3m)) | CONFIRMED | log 3 - 1 <= 1; R'_J in [log^2(3m), 2log^2(3m)), A_0 + 1 + 2log R'_J = O(log(3m)). | no |
| Thm 4.1 total | all within C(mu/log m + m^{39/20}) | CONFIRMED | m nu_m = O(m^{7/5} log^4 m); m^{19/10} log m <= C m^{39/20}. | no |
| WL change 4 | base estimate includes (nu_m + log(2t+2))/u explicitly | CONFIRMED | Correct and sharper than the notes' m^{4/5}/u, but see "densest sums: final bound" for the absorption link. | no |
| Thm 4.1 constants (F6) | C_7..C_10 absolute; no dependence on level, stage or m | CONFIRMED | They depend on D_*, C_2, c_1, C_nu, all absolute; eta uses one C_9 for all t'. | no |
| Rem 4.2 row bound | full rounds at R_j = 2^{j+1}, first-round anchors raw: C(mu log(em/u)/log m + m^{39/20}) | CONFIRMED (sketch; re-derived) | First round: C(m/log m + m^{9/10}) anchors at uA_0 each, giving C(mu A_0/log m + m^{19/10} log m). Later rounds: the closing-round accounting of Thm 4.1 with 4A_0 replaced by 2: per anchor nu_m + c_1 u 4^{-j}(A_0+O(j)), anchors O(m(j+1)/log m + m^{9/10}), sum C(mu A_0/log m + m nu_m + m^{19/10}). Final rows as in Thm 4.1. So "the same accounting" is accurate; the text does not show it. | no |
| Rem 4.2 N_H bound | via Section 5 + Jensen: C(d log(en^2/d)/log n + n^{39/20}) | CONFIRMED | With w = m'u, M = m'^2: sum w log(eM/w) <= W log(e sum M/W) (log-sum), sum M = O(n^2), W <= Cd, monotone in W. Permutation cost n log n <= n^{39/20}. The O(n^2 loglog n/log n) sample size then follows with Prop 5.2 for d < n^2/log^4 n and the union bound of Cor 1.2. | no |
| Rem 4.2 / Sec 1 table row 1 | direct localization: O(n^2 loglog n/log n) entries; "implied bound on log|H_n|" O(n^2 loglog n/log n) | IMPRECISE | Supported by the remark (above). But at d = n^2 the remark's own bound gives log N = O(n^2/log n), Blackthorn's bound, since log(en^2/d) = 1; the third column means "implied via pigeonhole from the sample size", which the header does not say. A reader may infer that direct localization does not reach Blackthorn's global bound. | cosmetic |
| Lem 5.1 | distinct Hadamard H, Y differ in >= n entries | CONFIRMED | j not in R: <x,h_j> = <y_i,y_j> - <h_i,h_j> = 0 (i != j). Rows of H form an orthogonal basis, so x = Px; |x_c| = |<Pe_c,x>| <= sqrt(P_cc)||x||; ||x||_inf = 2, ||x||_2 = 2|supp x|^{1/2}. | no |
| Prop 5.2 identities | E[b_J Y_{Jc}] = x_c, E[b_J^2] <= T, |b_J| <= T | CONFIRMED | (1/n) sum_j <y_j,x> Y_{jc} = (1/n)(Y^T Y x)_c = x_c; (1/n)||Yx||^2 = ||x||^2; ||x||_1 <= T. b_j formula uses <y_j,y_i> = n 1[j=i]. | no |
| Prop 5.2 Bernstein | error prob <= 2exp(-3s/(32T)) <= 2e^{-10L} | CONFIRMED | Centered summands bounded by T+1 <= 2T, variance <= T, deviation 1/2: exponent s(1/4)/(2(T + 2T/6)) = 3s/(32T); s >= 120TL gives 11.25 L >= 10L. | no |
| Prop 5.2 rounding/decoding | "round to the nearest element of {0,+-1}" then record "the positions where the row rule errs" | GAP | x_c = (y_ic - h_ic)/2 takes only the two values 0 and -h_ic. If the rounded value is the inadmissible +h_ic, the position is an error but the true value can be either admissible value, so error positions alone do not determine Y and the stated code is not injective. The notes (private-notes/3.md) avoid this by mapping invalid values to a fixed sign. Repair (verified): round to the nearer of the two admissible values 0 and -h_ic (equivalently predict the sign y_ic directly); |avg - x_c| < 1/2 still forces a correct prediction because the admissible values are 1 apart, so the error bound is unchanged, and an error position then determines the entry. Same for the column rule. | must-fix (one phrase) |
| Prop 5.2 counts | expected changes 2sd/n, expected errors 4n^2e^{-10L}; Markov gives 8sd/n and 16n^2e^{-10L} | CONFIRMED | A uniform sampled row has expected d/n changes; row-rule and column-rule errors each <= 2n^2 e^{-10L}; the column center H' is a function of (H,Y) only, so the column-sample analysis is valid. Each Markov event fails with prob <= 1/4. | no |
| Prop 5.2 binomial formula | log C(M, <=k) <= k log(eM/k) | IMPRECISE | Valid only for k <= M. For the sampled-change array, k = 8sd/n can exceed M = 2sn when d > n^2/4, and k log(eM/k) < M log 2 once k > ~2.6M (k/M = 4d/n^2 <= 4). Fix: use min(k,M) (M log 2 when k > M); then M = 2sn <= 8sd/n and the O((sd/n)L) bound stands. The notes state this case. | cosmetic |
| Prop 5.2 final comparison | each cost term O(d sqrt(delta) L^2); last via dL >= n log(en) | CONFIRMED | s <= C sqrt(d) L; (sd/n)L <= C d sqrt(delta) L^2; n^2 delta^{10} L = d delta^9 L; (s+T)log(2n) <= C sqrt d L log(2n) <= C d^{3/2}L^2/n iff n log(2n) <= C dL, and d log(en^2/d) is increasing on [n,n^2] with value n log(en) at d=n. | no |
| Thm 1.1 small d | sqrt(delta) log^2(e/delta) increasing for delta <= e^{-3}; value O((loglog n)^2/log^2 n) at log^{-4} n | CONFIRMED | Derivative delta^{-1/2} log(e/delta)(log(e/delta)/2 - 2) > 0 iff delta < e^{-3}; numerically confirmed. log^{-4} n <= e^{-3} needs n >= 9; bounded n trivial: n^2 log 2 <= C n/log n. (loglog n)^2/log n is bounded, so C d/log n. | no |
| Thm 1.1 alternating squares: Grams and caps | Gram of rows l+1..m on the first m columns, then of columns l+1..m on the first l rows, known at encoding time; caps min(a_{l+1},m), min(b_{l+1},l); t <= width | CONFIRMED | All entries outside the leading m x m block are known; YY^T = nI and Y^TY = nI give the Grams after subtracting known entries. Sorting by full distance gives a_i <= a_{l+1} for i > l; restricted distance <= full distance and <= width. Column step: m-l <= l columns of length l, so Theorem 4.1's t <= m holds. | no |
| Thm 1.1 widths | every width > sqrt n/2, log >= (1/2)log n - 1 | CONFIRMED | Row step only at m > sqrt n; column width l >= m/2. Needs n large for (1/2)log n - 1 >= (1/4)log n; bounded n trivial. | no |
| Thm 1.1 disjoint charge | sum_m m min(a_{l+1},m) <= C sum a_i <= Cd | CONFIRMED | Interval ceil(l/2)+1..l has floor(l/2) indices with a_i >= a_{l+1}; next interval ends at ceil(l/2), so the intervals are disjoint; m/floor(l/2) <= 8 for m >= 4. Same for columns with l b_{l+1}. | no |
| Thm 1.1 absorption and uniform C | m^{39/20} terms geometric; n^{39/20} + n log n = O(d/log n) for d >= n^2/log^4 n; C uniform in n >= 2 | CONFIRMED | Needs n^{39/20} log^5 n <= C n^2, i.e. log^5 n/n^{1/20} <= C: true with an absolute but large C (numerical sup 6.7e7, at log n = 100). The constant is uniform because small n is trivial and every estimate holds with absolute constants. | no |
| Cross-refs Secs 4-5 | references to Sec 3, Prop 3.1, Lemmas 2.2, 2.3(c), 2.4, 2.7, 2.10, eq.(2), (4), Thm 4.1, Prop 5.2, Sec 1 | CONFIRMED | All \ref targets resolve to the intended statements in the compiled PDF. | no |
| WL source map numbering | writing-log map (Lemma 2.6 nu_m, 2.7 rank, 2.8 anchors, Prop 3.2, Lemmas 3.3, 3.4) | IMPRECISE | Compiled PDF: Lemma 2.7 cheap projections, Lemma 2.9 rank, Lemma 2.10 anchors, Prop 3.1, Lemmas 3.2, 3.3. The writing log is stale (not the manuscript). | cosmetic |

## 2. Coverage

Checkable statements in axis B: 52 rows above (all IDs requested in the brief, plus WL changes 3, 4, 5 and F6).
Checked: 52. Not reached: none. Not checked (outside axis, black-boxed): the internal proofs of Prop 3.1, Lemmas
3.2-3.3, and Section 2 lemmas; Section 6 (consequences), which uses Theorem 1.1 and Lemma 5.1.

Side observation outside axis (for the Section 6 auditor, not counted): the proof of Corollary 1.2 writes
sum_{d=n}^{n^2} N_H(d) e^{-qd}, which treats N_H(d) as a count at distance exactly d; with N_H(d) defined as "at most d"
this sum still upper-bounds the failure probability (each competitor appears in every term d >= its distance), so it is
correct but loose.

## 3. Suggested edits (separate from findings)

E1 (must-fix, Prop 5.2 GAP). Replace
"average $b_JY_{Jc}$ over them, and round to the nearest element of $\{0,\pm1\}$."
with
"average $b_JY_{Jc}$ over them, and round to the nearer of the two possible values $0$ and $-h_{ic}$ of $x_c$."
and in the transposed rule add "(again rounding to the two possible values)". Verified: an error still requires a
deviation of at least 1/2, so the Bernstein bound is unchanged, and each recorded error position determines its entry.

E2 (densest sums link). Replace
"using $a_s<T$, $u\ge m^{9/10}$ and $e^{-t'/4}\ge(eA_0)^{-1/2}\ge m^{-1/2}$."
with
"using $a_s<T$, $(\nu_m+\log(2t+2))/u\le Cm^{-1/2}\log^4(3m)$ and $e^{-t'/4}\ge(eA_0)^{-1/2}\ge(e(1+\log m))^{-1/2}$."

E3 (closing rounds). In the display, replace $c_1u(A_0+2+2j)$ by $2c_1u(A_0+2+2j)$ (or write $c_1u\log(48mA_0^24^j/u)$
and note it is at most $2c_1u(A_0+2+2j)$).

E4 (opening count). Replace "the opening adds at most $m(10\log R_0/\log m+2m^{-1/10})$" with "the opening adds at most
$m(10\log R_0/\log m+2m^{-1/10})$ (the proof of Lemma~\ref{lem:anchors} with $J=[m]$ fixed)". Same for the closing
rounds, or keep the lemma and double the bound.

E5 (eq. (4) cross term). After "Since $T^{-1/3}\le\ldots$," insert: "and $(1+H_{k_s})(e^{C_8T^{-1/3}}-1)\le C(1+H_{k_s})T^{-1/3}$, which is
$O(t'^{-1/3})$ for $t'<1$ and $O(e^{-t'/24})$ for $t'\ge1$,".

E6 (t'<1 branch). Replace "If $t'<1$, skip the round, put $R_0=1$, $U_0=\{0\}$" with "If $t'<1$, skip the round, put
$R_0=1$, $W_0=W_S$, $U_0=\{0\}$"; and "which is $R_0$-weakly stable by Lemma~\ref{lem:potential}(c); for $t'<1$ it is a
sublattice of $\Z^m$" with "which for $t'\ge1$ is $R_0$-weakly stable by Lemma~\ref{lem:potential}(c) and for $t'<1$ is
a sublattice of $\Z^m$, hence weakly stable".

E7 (notation). Rename the level parameters $a_i$ in Section 4 to $\alpha_i$ (so $\alpha_0=A_0$), keeping $a_0$ for the
constant of Proposition 3.1 and $a_j$ for rows.

E8 (Prop 5.2 binomial). Replace "With $\log\binom{M}{\le k}\le k\log(eM/k)$" with "With $\log\binom{M}{\le k}\le
k\log(eM/k)$ for $k\le M$ and $\le M\log2$ otherwise".

E9 (table row 1). Retitle the third column "Bound implied by pigeonhole", or add after the table: "At $d=n^2$ the direct
localization itself already gives $O(n^2/\log n)$; the row records what its sample size implies."

E10 (Remark 4.2, optional). Add: "The first round adds $O(m/\log m+m^{9/10})$ anchors at cost $uA_0$ each; the later
rounds are paid as the closing rounds in the proof of Theorem~\ref{thm:rows}."

E11 (writing log). Update the source-map numbering to the compiled PDF (Lemma 2.7 cheap projections, 2.9 rank,
2.10 anchors; Prop 3.1; Lemmas 3.2, 3.3).

## 4. Verdict

One must-fix gap (Prop 5.2 rounding makes the correction code non-injective in the inadmissible-value case; repaired
by one phrase, matching the notes). Everything else in Theorem 4.1, Remark 4.2, Lemma 5.1, Prop 5.2 and the proof of
Theorem 1.1 was re-derived and holds; the eight imprecisions are constant-level or presentational. The lists are not
nested across stages, and that is legitimate (row "lists reset"). Constants are absolute and uniform in n >= 2.

```
VERDICT
claims_total: 52
claims_checked: 52
confirmed: 43  wrong: 0  overclaim: 0  gap: 1  imprecise: 8  unverifiable: 0
must_fix: 1
verdict: SURVIVES-WITH-FIXES
```
