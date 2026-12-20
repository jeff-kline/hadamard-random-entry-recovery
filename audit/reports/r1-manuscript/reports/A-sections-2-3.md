# Audit r1, axis A: Sections 2 and 3 of main.tex

Auditor: cold adversarial reader, 18 December 2026. Sources: frozen/main.tex, frozen/main.pdf (numbering),
private-notes/1.md §38.1–38.2, §41.1–41.3, §42.1–42.4, the text of Blackthorn 2612.00850v1
(Definition 2.1, Proposition 2.3 and its proof, §3 setup, Step 3).

**Numbering.** The compiled PDF numbers Section 2 as: Definition 2.1, Lemma 2.2 (ball), Lemma 2.3
(potential), Lemma 2.4 (quotient count), Lemma 2.5 (fibres), Definition 2.6 (cheap), Lemma 2.7 (cheap
projections), Remark 2.8 (Banaszczyk), Lemma 2.9 (rank under coordinate extension), Lemma 2.10 (anchors
under a fixed law); Section 3: Proposition 3.1, Lemma 3.2 (entropy experiment), Lemma 3.3 (law). The audit
brief and writing-log.md use older numbers (Lemma 2.6 = cheap projections, 2.7 = rank, 2.8 = anchors;
"Prop 3.2", "Lemma 3.3, 3.4"). I use PDF numbers below.

## Method

For each item I wrote a sketch or attack (section "Reconstructions") before checking the manuscript proof,
then checked each step against the manuscript, the notes and Blackthorn. Numeric thresholds were checked
with a short script (venv Python): (M5) needs a ≥ 6.14; the array constant log((a+1)/(a−1)) ≤ 3/a, the
(M3) step 3a/4 + log 2 ≤ a and the (M4) step a + log 4 ≤ 2a hold for all a ≥ 3.

## 1. Per-claim table

| ID | claim (short) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| Def 2.1 + following sentence | weak stability; sublattices inherit it; sublattices of Z^m weakly stable | CONFIRMED | Matches Bl Def 2.1. Integer Gram determinant ≥ 1. | no |
| Lem 2.2 | Bl (2.1) verbatim | CONFIRMED | Hypotheses h ≥ 1, D ≥ 1, N ≥ 0, A* ≥ 0, rank ≤ hN, radius ≤ A*√N, any translate: all match Bl Prop 2.3. The bound is multiplicative, (1+(8πe+12)A*²)(N/D²)log(3hD²). The text extraction loses the parentheses, but Bl's proof says explicitly "the right side of (2.1) is (1+(8πe+12)A*²)UZ" with U = N/D², Z = log(3hD²), and Step 3 / Cor 2.4 use the same product form. Nothing is dropped. | no |
| Lem 2.3(a) | minimum and unique largest minimizer exist; −dim U_R(W) log R ≤ Φ_R(W) ≤ 0 | CONFIRMED | Existence and uniqueness are in Bl §3 (exterior-product finiteness plus submodularity (3.1)). Upper bound: V = {0}. Lower bound: Φ = P_R(U) = log det Λ(U) − dim U log R, with det Λ(U) ≥ 1. This is stronger than the notes' −dim(W) log R, and it is correct. | no |
| Lem 2.3(b) | W' ⊆ W ⇒ Φ_R(W') ≥ Φ_R(W), U_R(W') ⊆ U_R(W) | IMPRECISE | True. The first claim holds because a minimum over a smaller set cannot be smaller. Bl states nesting only for W_{S'} ⊆ W_S, but his argument uses only (3.1) for arbitrary rational V1, V2, so it holds for any rational W' ⊆ W (the notes say this too). The manuscript cites Bl without saying that the argument carries over. | cosmetic |
| Lem 2.3(c) | π_{W∩U^⊥}Λ(W) is R-weakly stable; hence every sublattice of Λ(W∩U^⊥) is R-weakly stable | CONFIRMED | Bl's second bullet shows each rank-r sublattice of Q has covolume > R^r; the argument is valid for any rational W. Λ(W∩U^⊥) ⊆ Λ(W) is fixed by the projection, so it is a sublattice of Q, and sublattices inherit D-weak stability. | no |
| Lem 2.4 | quotient count with c_1 = 1+4(8πe+12) | CONFIRMED | y − y0 ∈ Z^m ∩ S = Λ(S). The projections lie in one translate of Q, of rank ≤ m, R-weakly stable, in a ball of radius ≤ 2r. Lemma 2.2 with N = r², h = m/r² ≥ 1 (uses r² ≤ m), D = R ≥ 1, A* = 2 gives (1+4(8πe+12))(r²/R²)log(3mR²/r²). Injectivity of p ↦ point: distinct projections are distinct lattice points. The last claim is clear. The notes' (95) carried an additive "C(1+…)"; Bl's multiplicative form makes the "+1" unnecessary, so dropping it is correct. | no |
| Lem 2.5 | (2b+1)^r fibre bound | CONFIRMED | r coordinates give a basis of the dual of the subspace; restriction is injective on F. | no |
| Def 2.6 | cheapness thresholds | CONFIRMED | Same as Bl's terminal-pair conditions: d_R < (log n)/10, k_R < ⌊n^{1/10}⌋, R ∈ [2, 2log²(3n)]. | no |
| Lem 2.7 (legitimacy) | Bl Step 3, third bullet, for an arbitrary rational W (incl. W ∩ E_J) | CONFIRMED | I checked each ingredient for arbitrary rational W. (i) Rπ_U x ∈ RΛ(U)* because ⟨π_U x, v⟩ = ⟨x, v⟩ ∈ Z for v ∈ Λ(U). (ii) π_U x ⊥ U' because U' ⊆ W ∩ x^⊥ ⊆ U. (iii) Λ(U') is saturated in Λ(U), so dual coarea gives covol Γ = R^k det Λ(U')/det Λ(U) = exp(Φ_R(W∩x^⊥) − Φ_R(W)), with k = dim U − dim U' (I checked the P_R algebra). (iv) Weak stability of ΔΓ*, reverse Minkowski, Banaszczyk and the greedy spanning set use only (i)–(iii) and the rank and covolume bounds. (v) The catalogue depends only on (m, R, U_R(W)). (vi) ‖Rπ_U x‖ ≤ R√m with K = 1. Nothing uses that W = W_{S*} or uses π_{W^⊥}x. | no |
| Lem 2.7 (proof summary) | proof paraphrase | IMPRECISE | The summary names only the spanning-vector count (first assertion of Bl Prop 2.3). Bl's ν_n also counts the lattice points of Λdual ∩ V ∩ B(0, R√m) in each catalogued span, (1+2R√m)^{k0} = exp(O(m^{1/10}log m)). That term is absorbed in ν_m (it needs m ≥ m0 and R ≤ 2log²(3m)). Not wrong, only incomplete as a summary. | cosmetic |
| Rem 2.8 (transference) | λ_1(Γ*) ≥ 1/Δ, λ_k(Γ) ≤ kΔ < m^{1/5}, ν'_m = O(m^{1/2} log m) | CONFIRMED | Banaszczyk: λ_k(Γ)λ_1(Γ*) ≤ k for rank k. Weak stability of ΔΓ* applied to rank-1 sublattices gives Δλ_1(Γ*) ≥ 1. Counting: ⌈4πe m^{2/5}⌉ in Bl Prop 2.3(i) gives O(m^{2/5} log m) per vector, times k0 < m^{1/10} vectors, plus O(m^{1/10} log m) for lattice points: O(m^{1/2} log m). | no |
| Rem 2.8 ("every use below needs only O(m^{3/5})") | sufficiency of a weaker ν_m | CONFIRMED (Sec 3 only) | Sec 3 needs k m^{1/5} ν_m ≤ C k u/a with u ≥ m^{9/10} and a ≤ 1 + (log m)/10; O(m^{3/5}) suffices. The uses in Sec 4 (lines 362, 374 of main.tex) are outside this axis and were not checked. | no |
| Lem 2.9 | dim U_{√R}(V∩E_K) ≤ 2(w+d_0) | CONFIRMED | Every step checked. (1) P_{√R}(U') ≤ 0 gives det Λ(U') ≤ R^{r/2}. (2) ker p ∩ U' = U' ∩ E_J because U' ⊆ E_K, so the codimension is ≤ |K∖J| and the rank is ≥ r − w. (3) Coarea applies because Y = U' ∩ E_J is rational, so Λ(U') ∩ Y spans Y. (4) p = p∘π on U' because v − πv ∈ Y ⊆ ker p. Injectivity: p(πv) = 0 ⇒ πv ∈ Y ∩ Y^⊥ = 0. (5) An injective linear map of norm ≤ 1 does not increase covolume, so det πΛ ≥ det pΛ. (6) pΛ(U') ⊆ Z^{K∖J}, so the integer Gram gives det ≥ 1 (equal to 1 if rank 0). (7) Y ⊆ V∩E_J, so P_R(Y) ≥ Φ_R(V∩E_J) ≥ −dim U_R(V∩E_J) log R ≥ −d_0 log R by Lem 2.3(a). (8) log R > 0 is needed to multiply dim Y ≥ r − w by log R; it holds because R > 1. Chain: (r/2)log R ≥ (r−w−d_0)log R. | no |
| Round definition | (R,μ,ε)-round and its terminal property | CONFIRMED | Terminates since t is finite. The terminal property is the stopping rule. | no |
| Lem 2.10 + WL change 1 | ≤ ε^{-1}E_μ|J|(10 log R/log m + 1/⌊m^{1/10}⌋) for any law μ and threshold ε | CONFIRMED | The sequence S_j depends on μ and the rows, not on J. For fixed J, Φ_R(W_{S_j}∩E_J) is nondecreasing in [−|J|log R, 0] (Lem 2.3(a) with dim U ≤ |J|, and 2.3(b)), and dim U_R is nonincreasing in [0,|J|]. So the number of non-cheap steps is ≤ 10|J|log R/log m + |J|/⌊m^{1/10}⌋. Summing the per-step probabilities (each > ε) gives εN ≤ E[count]. Nothing uses a product law or the threshold 1/4. The generalization in the writing log is valid. | no |
| Sec 3 preliminaries | Y_k facts, monotonicity, log|C_i| ≤ uH_1 | CONFIRMED | ‖y‖_1 ≤ ‖y‖_2² for integer y. (x−h_i)/2 ∈ Y_1 because its norm² ≤ u. | no |
| Prop 3.1 statement | law depends only on (m,G,(h_i),u,S,(a_j)_{j∈S},C,k); E|J| ≤ 3eme^{-a/4}; anchor bound; definition of C'; true rows kept; (2) | CONFIRMED | Types, goodness, rates, Θ and permitted sets depend only on (m,u,k,C,(h_i)) and the absolute constants, so the listed data is a superset. No unknown row outside S enters μ. (2) is equivalent to 1+H_k ≤ (1+C_2a^{-1/3})(1+P), which matches §1.3. | no |
| Remark after Prop 3.1 (WL change 2), c ≥ 2, kcu ≤ m | a ≤ log(em/u) ≤ 1 + (log m)/10 ⇒ m ≥ e^{10(a_0−1)} | CONFIRMED | k ≥ 1 and u ≥ m^{9/10} give the first claim. c = ⌊e^{a/2}⌋ ≥ ⌊e^{1.5}⌋ = 4. kcu = cw ≤ e^{a/2}·eme^{-a} = eme^{-a/2} ≤ m for a ≥ 2. R = 2a² ≤ 2log²(3m) since a ≤ log(3m). | no |
| Sec 3.1 types/goodness/permitted | d_0 ≤ wm^{-1/10}; cwe^{a/4} ≤ eme^{-a/4}; finiteness | CONFIRMED | d_0/w = m^{4/5}/u ≤ m^{-1/10}. c ≤ e^{a/2} and w = eme^{-a}. Finiteness: Y_k(C) is finite, and so are the representations. | no |
| Lem 3.3 (minimax) | some law on permitted sets makes every large type bad w.p. > β | CONFIRMED | Finite game. If no law works, the value is max_μ min_τ ≤ β, so some ν on large types has max_J P_ν(bad) ≤ β. Lemma 3.2 then gives E_ν r ≤ (1+C_3a^{-1/3})P + C_3a^{-1/3} < Θ, strictly, since C_1 = C_3 + 1 and a^{-1/3} > 0. This contradicts r > Θ on the support. Quantifiers are in the right order: ν exists only in the proof. | no |
| Canonical rational law | strict linear inequalities ⇒ rational point; first in enumeration | CONFIRMED | The coefficients involve β = a^{-3}, which is generally irrational, so "rational system ⇒ rational solution" is not the reason. The claim still holds: the feasible set is a nonempty, relatively open subset of the simplex, and rational points are dense in the simplex. The point mass at ∅ covers the case with no large types. μ is supported on permitted sets, so E_μ|J| ≤ 3eme^{-a/4}. | no |
| Lem 3.2 setup | |D| ≤ cwe^{a/4}; J_i permitted; J_i ⊥⊥ (T_i,Y_i); K∖J_i ⊆ supp Y_i; E#bad ≤ βc | CONFIRMED | Markov on Σp_j ≤ w. |J_i| ≤ cwe^{a/4} + (c−1)w ≤ 3cwe^{a/4}. D is deterministic given ν. P(T_i bad on J_i) = E[P_ν(bad on J_i) given J_i] ≤ β because J_i is always permitted. | no |
| Lem 3.2 signs, Z | ‖Z‖² ≤ cw; Z ∈ Y_{kc}(C) | CONFIRMED | Greedy signs make the cross terms ≤ 0. Concatenation gives kc summands in Z(C). | no |
| (M1) | H(Z) ≤ cwP | CONFIRMED | kcu = cw. | no |
| (M2) | ≤ 2c log 2 | CONFIRMED | | no |
| (M3) | E|E| ≤ s̄ = cwe^{-a/4}; Ent(E) ≤ s̄ log(em/s̄) ≤ cwae^{-a/4} | CONFIRMED | j ∈ E needs ≥ 2 nonzero summands, and the Y_h are iid, so P(j ∈ E) ≤ C(c,2)p_j² ≤ c²p_j². Summed over j ∉ D: ≤ c²·max_{j∉D}p_j·Σp_j ≤ c²(e^{-a/4}/c)w = cwe^{-a/4}. Ent ≤ Σh(P(j∈E)) ≤ m·h(s̄/m) ≤ s̄ log(em/s̄); monotonicity needs s̄ ≤ m/2, which holds since s̄ ≤ eme^{-3a/4}. cw ≥ (e/2)me^{-a/2} (⌊x⌋ ≥ x/2), so log(em/s̄) ≤ 3a/4 + log 2 ≤ a for a ≥ 2.78. | no |
| (M4) | #{x ∈ Z^m: ‖x‖_1 ≤ s} ≤ (4em/s)^s; cost ≤ 2cwa^{-2} | CONFIRMED | Count ≤ 2^s·C(m+s, s) ≤ (4em/s)^s for s ≤ m. βc·w(a+log 4) ≤ 2cwa^{-2} iff a ≥ log 4. Bounded given the flags in (M2). | no |
| (M5) | ‖b_i‖_1 ≤ 2βw; cost ≤ k log 2 + 2βw log(2ema³/w) ≤ k log 2 + 4wa^{-2} | IMPRECISE | The count is right: |I_i| ≤ 2βk summands of ℓ¹ ≤ u, and real s is handled because s log(4em/s) is increasing. The condition "2βw ≥ 1" is not needed. But the last inequality is equivalent to log(2a³) ≤ a, which fails for 3 ≤ a < 6.14. It holds under "a_0 large enough", which the paper assumes, but the text does not say so here. | cosmetic |
| (M6) | Lem 2.4 at scale √R; cost ≤ c_1w(a+log 6a²)/(2a²); dim U'_i ≤ 4w via Lem 2.9 | CONFIRMED | Members of F_{I_i,b_i} supported in K have differences in V_i ∩ E_K (rational) and norm ≤ √w, with w ≤ m. log(3mR/w) = a + log(6a²) − 1. The decoder knows K = D ∪ supp Z ∪ E. Lem 2.9 applies with V = V_i, J = J_i ⊆ K, |K∖J_i| ≤ w, and goodness at scale R on J_i; d_0 ≤ w gives 4w. J_i is used only in the analysis. | no |
| (M7) | pivots ≤ 4w; non-pivot values determined; q_ij and Ŷ computable by the decoder | CONFIRMED | Pivots are a greedy basis of the coordinate functionals off D on U'_i, so there are ≤ dim U'_i. At a non-pivot, v(j) is a combination of earlier v(j'), with v = Y_i − y_i^0. Coordinates outside K are never pivots. The decoder has T_i, Z, τ_i and the prefix. Integer corrections. | no |
| (M8) | D-entries; dim U_R(V_i∩E_D) ≤ d_0; cost c_1(w/R²)log(3mR²/w) + d_0 log(3√m) | CONFIRMED | V_i∩E_D ⊆ V_i∩E_{J_i}, so Lem 2.3(b) and (3) apply. Lem 2.4 at scale R, then Lem 2.5 with b = √w ≤ √m, 2√w+1 ≤ 3√m. Nesting via D ⊆ J_i. | no |
| Error bound 1 | E(error, q < ρ) ≤ w√(8L/a) | CONFIRMED | Tower property: E N_i = E Σ q_ij 1[q_ij < ρ]. h(q) ≥ q log(1/ρ) = qa/8. Chain rule: E Σ_{j∉D} h(q_ij) ≤ H(Y_i given T_i) = wL. Then Cauchy–Schwarz and Jensen. | no |
| Error bound 2 | E(error, q ≥ ρ) ≤ e^{-a/8}w | CONFIRMED | Y_i(j) − τ_iZ(j) = −Σ_{h≠i}τ_iτ_hY_h(j). The event depends only on (T_i,Y_i) and is independent of the others. P ≤ p_j/ρ, and (c−1)p_j/ρ ≤ e^{-a/8} off D. | no |
| Integer-array entropy | Ent(X) ≤ λE‖X‖_1 + N log((1+e^{-λ})/(1−e^{-λ})); λ = log a, N = 4cw ⇒ ≤ cw[…+12/a] | CONFIRMED | Gibbs inequality against q ∝ e^{-λ‖x‖_1}. log((a+1)/(a−1)) ≤ 3/a for a ≥ 3 (checked). Cosmetic point: if u (hence w) is not an integer, use ⌊4w⌋ slots per index; pivots ≤ 2(w+d_0) is an integer ≤ 4w. | no |
| Lem 3.2 conclusion | other costs ≤ C_4cw/a; L ≤ P + C_5(1+L)a^{-1/3}; C_3 = 2C_5 | CONFIRMED | Each of (M2)–(M6), (M8) is ≤ C cw/a with an absolute C, using w ≥ m^{9/10} and a ≤ 1 + (log m)/10. (log a)a^{-1/2}√L ≤ C a^{-1/3}(1+L). For x ≤ 1/2: 1/(1−x) ≤ 1+2x and x+2x² ≤ 2x. | no |
| Prop 3.1 anchor count | ≤ C_2ma^{-4}/log m | CONFIRMED | a^6·3eme^{-a/4}(10 log(2a²)/log m + 2m^{-1/10}). Both terms are ≤ C ma^{-4}/log m, because a^{10}e^{-a/4}log(2a²) is bounded (absolutely, by about 4·10^{12}) and m^{9/10}log m ≤ C m. | no |
| Prop 3.1, true rows kept | a_i ∈ C'_i | CONFIRMED | Anchor equations, terminal property of the round. | no |
| Prop 3.1 fibre costs | k log(2t+2) + km^{1/5}(ν_m + log(1/ε)) ≤ C_6w/a | CONFIRMED | ≤ 2t+1 patterns per position. ≤ m^{1/5} steps (each drop > m^{4/5}). k m^{3/5}log^5 m ≪ k m^{9/10} ≤ w. u ≥ m^{9/10} is used here. | no |
| Prop 3.1, existence of J | some J in the event with an ε-fraction cheap | IMPRECISE | True, and stronger than stated. With B the event, μ(B) > 2ε, and E_μ[1 − frac] ≤ ε, we get E[1_B·frac] ≥ μ(B) − ε > μ(B)/2, so some J ∈ B has frac > 1/2 ≥ ε. The text gives only "because each member is cheap with probability ≥ 1−ε" and does not use μ(B) > 2ε explicitly. | cosmetic |
| Prop 3.1, dimension drop | differences stay in V_ℓ ∩ U_J^⊥; drop = dim π_{U_J}V_ℓ | CONFIRMED | Same value of Rπ_{U_J}x ⇒ difference ⊥ U_J. Rank–nullity for π_{U_J}restricted to V_ℓ. Lem 2.7 applies: x_ℓ is a sign vector, ‖x_ℓ‖ = √m, W ∩ E_J is rational, R is in range, m ≥ m0. Later positions only shrink the family, so earlier V_ℓ stay valid. | no |
| Prop 3.1 Markov | P(|I(J)| > 2βk) ≤ ε/β = β | CONFIRMED | E|I(J)| ≤ 2εk from the stopping rule per position; a^{-6}/a^{-3} = a^{-3}. | no |
| Prop 3.1 subspace argument | dim U_R(V_{I,b}∩E_J) ≤ dim π_{U_J}X ≤ d_0 | CONFIRMED | Labels and signs are fixed, so class differences are Σ_{ℓ∉I}σ_ℓ(z_ℓ−z'_ℓ) ∈ X. Lem 2.3(b) gives ⊆ U_J. A subspace of U_J ∩ X equals its own projection, which lies in π_{U_J}X. The projection of a sum is the sum of the projections. | no |
| Prop 3.1, reduced family is a type | F ⊆ Y_k(C') ⊆ Y_k(C), representations from Z(C') ⊆ Z(C) | IMPRECISE | Correct, and F is nonempty. Small notational gap: the proof fixes the labels i_ℓ of the summands, but a type's representation (§3.1) records only the vectors z_ℓ ∈ Z(C). A vector z can come from several labels, so "fix one representation" should mean a representation together with a choice of label per nonzero summand. Labels are then forgotten when forming the type. | cosmetic |
| Prop 3.1 constants | "C_2 = C_1 + C_6 (also absorbing the anchor count constant)" | IMPRECISE | (2) holds with C_1 + C_6 (C_6/a ≤ C_6a^{-1/3}). The anchor bound needs its own constant C_A. As written, C_2 = C_1 + C_6 conflicts with the parenthetical. It should be C_2 = max(C_1 + C_6, C_A). All of C_1, …, C_6 and C_A are absolute: none depends on m, k, the level or the stage. | cosmetic |
| Cross-refs, Secs 2–3 | Lemma/section references | CONFIRMED | Lem 2.4 proof → 2.3(c), 2.2. Lem 2.7 proof → 2.3(b). Lem 2.9 → 2.3(a). Lem 2.10 → 2.3. (M6) → 2.4, 2.9. (M8) → 2.3(b), 2.4, 2.5. Prop 3.1 proof → 2.10, 2.7, 2.3(b), 3.3. §3.2 label correct. All point to the right items in the PDF. | no |
| WL numbering | writing-log source map and flag F6 numbering | IMPRECISE | writing-log.md says "Prop 3.2", "Lemma 3.3, 3.4", "C_2 in Prop 3.2". The PDF has Prop 3.1 and Lemmas 3.2, 3.3. The audit brief's "Lemma 2.6/2.7/2.8" are PDF 2.7/2.9/2.10 (Definition 2.6 and Remark 2.8 share the counter). This affects the log only, not the paper. | cosmetic |
| §1.3 vs Sec 3 | Method paragraph's one-level inequality, c, a | CONFIRMED | Algebraically equal to (2). The description of the entropy experiment and the minimax step matches Sec 3. | no |

## Reconstructions (written before reading each proof; abbreviated)

- **Lem 2.4.** Points y ∈ F lie in y0 + Λ(S). Project to S ∩ U^⊥; the image of Λ(S) is Bl's Q, which is
  R-weakly stable. The diameter is ≤ 2r, so Bl (2.1) applies with A* = 2. Expected form: a constant times
  (r²/R²)log(3mR²/r²) with no additive term. Matched.
- **Lem 2.9.** U' is a √R-minimizer, so its covolume is ≤ R^{r/2}. Deleting |K∖J| ≤ w coordinates leaves a
  kernel inside V ∩ E_J whose covolume is ≥ R^{dim − d_0}. Coordinate projection contracts volume, and an
  integral image has covolume ≥ 1. So r/2 ≥ r − w − d_0. Matched step for step.
- **Lem 2.10.** For each fixed J, a potential argument telescopes; then average over J. Requires that the
  chosen sequence not depend on J. Holds for any law and any ε. Matched.
- **Lem 3.3.** Apply von Neumann minimax to the finite game; Lem 3.2 rules out a mixed strategy of the
  type player supported on large types. For canonicity I first attacked the step "rational point" because
  β is irrational; the conclusion survives through relative openness and density.
- **Lem 3.2.** Attack points tried: (i) does the decoder need J_i? No. I_i is sent; J_i enters only the
  bounds of (M6) and (M8), and the pivots are computed from K and V_i. (ii) Is q_ij computable? Yes, from
  T_i and the prefix. (iii) Is K known? Yes, from D, Z and E. (iv) Independence in error bound 2: the event
  is (T_i,Y_i)-measurable. (v) Entropy of E without a per-draw bound: subadditivity suffices. No break.
- **Prop 3.1.** Attack points: whether μ depends on rows outside S (no); whether the reduced family is in
  the game's strategy set (yes, Z(C') ⊆ Z(C), same cap ku); whether Markov uses the right ratio
  (ε/β = β); whether the dimension argument needs X ⊆ W (only U_R(V∩E_J) ⊆ U_J via nesting). No break.

## 2. Coverage

Checkable statements in this axis: 47 (the 46 rows above, plus the Section 4 uses of ν_m that the second
sentence of Remark 2.8 refers to). Checked: 46. Not reached: Remark 2.8's sufficiency claim for the Section 4
uses of ν_m (main.tex lines 362 and 374). That belongs to the Section 4 axis.

Not re-verified here, used as citations: Bl Prop 2.3 and its proof; Bl Step 3 internals (reverse Minkowski
constant, Banaszczyk tail, L* radius). I checked that their hypotheses hold in the general-W setting. I did
not re-prove them.

## 3. Suggested edits (none must-fix; none verified by recompilation)

1. Lemma 2.3 proof, after "[Bl, §3, the paragraphs before Theorem 3.1]": add "; the arguments there are
   stated for W = W_S but use only (3.1) of [Bl] for arbitrary rational subspaces, so they apply to every
   rational W".
2. Lemma 2.7 proof: after "counted by the first assertion of [Bl, Proposition 2.3]" insert ", and within
   each of the resulting spans the at most (1+2R√m)^{⌊m^{1/10}⌋} points of RΛ(U)* of norm at most R√m are
   listed; both counts are absorbed in ν_m for m ≥ m_0".
3. (M5): replace "≤ k log 2 + 4wa^{-2} per index" with "≤ k log 2 + 4wa^{-2} per index, since
   log(2a³) ≤ a for a ≥ a_0 (a_0 ≥ 7 suffices here)".
4. (M3): after "By subadditivity and concavity" insert "(note s̄ ≤ eme^{-3a/4} ≤ m/2)".
5. (M7)/(M8) array: replace "with 4w slots per index" with "with ⌊4w⌋ slots per index" and "N = 4cw" with
   "N = c⌊4w⌋ ≤ 4cw".
6. Proof of Proposition 3.1, existence of J: replace "Such J exists because each member's x_ℓ is cheap with
   probability at least 1−ε." with "Such J exists: if B is the event, then μ(B) > 2ε and the expected
   fraction of members not cheap is at most ε, so the average over J ∈ B of the cheap fraction exceeds
   1 − ε/μ(B) > 1/2 ≥ ε."
7. Proof of Proposition 3.1: replace "Fix one representation of each y ∈ 𝒴_k(𝒞')" with "Fix one
   representation of each y ∈ 𝒴_k(𝒞'), together with a label i_ℓ ∉ S' for each nonzero summand".
   After "The resulting family, with its representations," add "(labels forgotten)".
8. Last sentence of Section 3: replace "which is (2) with C_2 = C_1 + C_6 (also absorbing the anchor count
   constant)" with "which is (2) for any C_2 ≥ C_1 + C_6; we take C_2 = max(C_1 + C_6, C_A), where C_A is
   the constant in the anchor bound".
9. Canonical law paragraph (optional precision): replace "defined by finitely many strict linear
   inequalities on the simplex of laws on permitted sets, so it contains laws with rational weights" with
   "a nonempty subset of the simplex of laws on permitted sets defined by finitely many strict linear
   inequalities, hence relatively open in the simplex; since rational points are dense in the simplex, it
   contains laws with rational weights".
10. writing-log.md (not the paper): update the source map to PDF numbering (Lemma 2.7 cheap projections,
    2.9 rank, 2.10 anchors; Proposition 3.1; Lemmas 3.2, 3.3) and flag F6 ("C_2 in Prop 3.1").

## 4. Verdict

```
VERDICT
claims_total: 47
claims_checked: 46
confirmed: 39  wrong: 0  overclaim: 0  gap: 0  imprecise: 7  unverifiable: 0
must_fix: 0
verdict: SURVIVES
```
