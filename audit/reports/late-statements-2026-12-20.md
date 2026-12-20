# Late-statements examination

Stage: LATE-STATEMENTS. Inputs: `main.tex`, `README.md` in this directory (SHA-256 checked against `inputs.sha256`: both match). Lean sources were read under `lean/` of the release repository (not built). The CI workflow `.github/workflows/lean.yml` was read. There was no network access, so Blackthorn's preprint, his Lean repository and Bshouty's paper were not consulted. Claims that depend on them are checked only for consistency with the paper's own statements about them.

Method: for each target I reconstructed what the underlying theorem supports, then compared the public sentence to that.

Abbreviations: Thm 1.1 = `cor:recovery`, Thm 1.2 = `thm:main`, Prop 1.3 = `prop:all`, Prop 1.4 = `prop:pigeon`, Cor 1.5 = `cor:predict`, Cor 1.6 = `cor:equiv`, Cor 1.7 = `cor:signs`, Rem 1.8 = `rem:noise`, Thm 1.9 = `thm:adaptive`, Cor 1.10 = `cor:adaptive`, Lemma 2.2 = `lem:ball`, Lemma 2.7 = `lem:cheap`, Lemma 2.9 = `lem:rank`, Lemma 3.2 = `lem:experiment`, Thm 4.1 = `thm:rows`, Lemma 5.1 = `lem:dist`, Prop 5.2 = `prop:sparse`, Lemma 7.4 = `lem:dtcount`, Cor 7.5 = `cor:dt`, Rem 7.3 = `rem:moshkov`.

## 1. Abstract (main.tex lines 48–58) and README introduction (README lines 9–17)

| ID | claim (location) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| A0 | The README introduction reproduces the abstract | CONFIRMED | Mechanical diff of main.tex 49–57 against README 9–17: the only difference is `Lean~4` against `Lean 4` (a TeX tie). Same content. | no |
| A1 | "A Hadamard matrix is determined by a vanishing fraction of its entries." (P1) | CONFIRMED | Headline. A3 and A13 make it exact. Earlier work also says: "every Hadamard matrix of large order n has a defining set within H_n of size O(n²/log n)". | no |
| A2 | For each fixed H of order n, a uniformly random set of O(N) entries determines it among all of H_n with probability → 1 (P1) | CONFIRMED | Thm 1.1 with q=C'/log n: failure ≤ n²e^{-qn/2}, and line 72: "⌈C'N_n⌉ uniformly random entries determine each preselected Hadamard matrix … with probability at least 1−n²e^{−C'n/(2 log n)}". | no |
| A3 | "This matches the scale of Blackthorn's upper bound exp(O(N))" (P1) | CONFIRMED | Line 63: Blackthorn bound exp(Cn²/log(3n)) = exp(O(N)). | no |
| A4 | Pigeonhole: recovering a positive fraction of H_n at every large order from o(N) random entries would improve that bound (P1) | CONFIRMED | Prop 1.4(i): "if for some fixed p>0 and some b_n=o(N_n), for all sufficiently large n with H_n≠∅ a random set of b_n cells … determines a uniformly random X∈H_n with probability at least p, then log\|H_n\|=o(N_n)". | no |
| A5 | Recovery results follow from a local counting theorem (P2) | CONFIRMED | Thm 1.1 proof: union bound over Thm 1.2. Cor 1.10 also uses Thm 1.9. | no |
| A6 | For n≥2, every Hamming ball of radius d, n≤d≤n², about an n×n sign matrix contains ≤ exp(O(d/log n)) Hadamard matrices (P2) | CONFIRMED | Thm 1.2: "for every n≥2, every n×n sign matrix H and every d with n≤d≤n², log max(1,N_H(d)) ≤ C d/log n". | no |
| A7 | The proof combines Blackthorn's determinant-potential method with an entropy argument for sums of sparse integer vectors (P2) | CONFIRMED | Section "Method" (lines 187–197). | no |
| A8 | "Predicting a single unseen entry characterizes when Blackthorn's bound can be improved" (P3) | CONFIRMED | Cor 1.6. The next sentence makes "improved" exact (exp(o(N))). | no |
| A9 | Choose H uniformly at random; along any infinite set of orders at which Hadamard matrices exist, count is exp(o(N)) iff o(N) uniformly chosen revealed cells suffice to predict a random unseen entry with error → 0 (P3) | CONFIRMED | Cor 1.6: "𝒩 an infinite set of orders n with H_n≠∅ … log\|H_n\|=o(N_n) … iff there are b_n=o(N_n) with e_{b_n}(n)→0". Cor 1.5 defines e_b over a uniformly random b-set M and a uniformly random unrevealed cell, as the least possible error. | no |
| A10 | At every order n≥2 admitting H, any fixed distinguishing set has > n²/4 cells (P4) | CONFIRMED | Prop 1.3. Lean `all_targets` has hypothesis `4 * M.card ≤ n ^ 2`. | no |
| A11 | O(N) adaptive queries identify every member with certainty (P4) | CONFIRMED | Cor 1.10: "for every n≥2 with H_n≠∅, a deterministic adaptive strategy identifies every member of H_n with at most K'n²/log n entry queries". | no |
| A12 | General code statement: if each codeword's expected number of competitors under p-sampling is ≤ 1/2, then O(pℓ) deterministic adaptive queries identify every codeword (P4) | CONFIRMED | Thm 1.9 and (eq:adapt). The text after it: "The left side … is the expected number of codewords other than x that agree with x on a random set of coordinates, each kept independently with probability p". | no |
| A13 | For t≥1, m≥2: O(t2^t log m) such queries identify every depth-t decision-tree function on m variables (P4) | CONFIRMED | Cor 7.5: "Let m,t≥1 … min{2^m, 2^{t+1}K(t log(6m)+log 4)} … In particular O(t2^t log m) queries suffice for m≥2". DT_t(m) is depth at most t, which includes depth t. | no |
| A14 | "improving Bshouty's deterministic bound O(t4^t log m)" (P4) | CONFIRMED | Line 627: Bshouty Thm 8 gives OPT_AD ≤ OPT_NAD ≤ O(t4^t log m). So his bound is an upper bound for deterministic adaptive cost, and "such queries" makes clear that the improvement is for adaptive strategies. Not checked against Bshouty's text (no network). | no |
| A15 | Thm 1.9 and the decision-tree application are formally verified in Lean 4 (P5) | CONFIRMED | `LocalCount/Adaptive/Theorem.lean` `adaptive_identification` (proof gives K=1188); `LocalCount/DecisionTree/Theorem.lean` `dt_dist`, `dt_count`, `dt_identification`. No `sorry`/`axiom` in the sources. CI runs a strict closure and axiom check for both. | no |
| A16 | Local counting theorem formally verified conditional on five explicitly stated lattice facts from the literature (P5) | CONFIRMED | `LocalCount/Final.lean`: `theorem local_count_of_inputs (b : L4Plus.AllInputs) : LocalCountStatement`. `AllInputs` has exactly five fields: `D : HeightData`, `quot_vol`, `ball`, `dual_vol`, `catalogue`. | no |
| A17 | "… and its consequences are formally verified conditional on five … facts" (P5; also README line 17 and line 35) | OVERCLAIM | Only Thm 1.1 (all three models) and Cors 1.5, 1.6, 1.7, 1.10 are formalized, as the paper's own list says (line 634). Remark 1.8 (noise) is a proved consequence of Thm 1.2 ("the union bound with Theorem 1.2 gives the claim", line 513), and the Lean header (`LocalCount/Statements.lean`) says "Not formalized at this tier: Remark 1.8 (noise)". The last sentence of Prop 1.4 is not formalized either (line 632). | **yes** |

## 2. "Formal verification" section (main.tex lines 629–636)

| ID | claim | outcome | evidence | must-fix? |
|---|---|---|---|---|
| F1 | Lean 4 formalization with Mathlib in `lean/` | CONFIRMED | `lean/lakefile.toml` requires `mathlib`; lib `LocalCount`. | no |
| F2 | No unproved statement; every formal proof uses only Lean's standard axioms | CONFIRMED | Grep of all `.lean` files (excluding `.lake`) finds no `sorry`, `admit`, `native_decide` or `axiom` declaration. `lean/ALLOW_SORRY` is absent, so the CI placeholder check is strict. The CI axiom result (given) is propext, Classical.choice, Quot.sound. `LocalCountStatement` is a `def … : Prop`, not an unproved theorem. | no |
| F3 | Thm 1.9 proved in full, Δ any positive-integer lower bound for the least distance; K=1188 | CONFIRMED | `adaptive_identification`: hypotheses `1 ≤ Δ`, `∀ x y, x ≠ y → Δ ≤ hammingDist x y`. `Adaptive/Final.lean:103`: `refine ⟨1188, ?_⟩`. The round bound `(Nat.log 2 (ℓ/Δ)+2)^2` equals (h+1)². | no |
| F4 | Lemma 7.4 and Cor 7.5 in full; the formal corollary asserts K≥1 independent of m,t | CONFIRMED | `dt_identification : ∃ K : ℝ, 1 ≤ K ∧ ∀ m t : ℕ, 1 ≤ m → 1 ≤ t → …`. | no |
| F5 | Prop 5.2 in full, with a counting Chernoff bound in place of Bernstein | CONFIRMED | `LocalCount/Sparse/Theorem.lean` `sparse_range` (for n≥1, which is more general); `Sparse/Chernoff.lean` "Counting Chernoff bound … no measure theory". | no |
| F6 | Prop 1.3 in full; Prop 1.4 apart from its last sentence (which uses Thm 1.1) | CONFIRMED | `all_targets`, `pigeonhole`, `pigeonhole_small_count`, `pigeonhole_large_count`. Prop 1.4's last sentence is "On 𝒩, Theorem 1.1 is optimal up to the value of the constant". | no |
| F7 | Thm 1.2 proved in the paper without conditions; formal verification conditional | CONFIRMED | Same evidence as A16. | no |
| F8 | Lean derives the statement of Thm 1.2 from five facts, which it takes as hypotheses and does not prove | CONFIRMED | `local_count_of_inputs (b : AllInputs) : LocalCountStatement`, with `LocalCountStatement := ∃ C, LocalCountBound C`. `LocalCountBound` (Defs.lean) has the same quantifiers as Thm 1.2 (n≥2, any sign matrix H, n≤d≤n²). | no |
| F9 | Fact 1: three properties of "the determinant H(V)" of V∩ℤ^m: H≥1, H=1 on coordinate subspaces, Stuhler H(V∩W)H(V+W)≤H(V)H(W) | IMPRECISE | `HeightData` fields `one_le`, `coord`, `submod` match. But in Lean, H is the squared covolume (`Height.lean`: "the squared covolume …"; `ld V = log(H V)/2`), while the paper's notation (line 205) uses det Λ for the covolume itself. All three properties hold for either, so the content stands. | cosmetic |
| F10 | The list of the five facts | IMPRECISE | The sentence gives four semicolon-separated items for "five facts" because "the volume identities for the projection … and for its dual" is two facts (`quot_vol`, `dual_vol`). The README numbers them 1–5 correctly. | cosmetic |
| F11 | Volume identities for the projection of V∩ℤ^m along T≤V and for its dual | CONFIRMED | `QuotVol`: `Vol (Q T V) (V ⊓ orth T) (ld V − ld T)`, where `Q T V = coprojU T '' Lam V`. `DualVolIdentity`: `Vol (Adual V) (V ⊓ orth T) (ld T − ld V)`, where `Adual V` is the dual lattice of Λ(V) in V. | no |
| F12 | Fact 4 = the lattice-point bound of Lemma 2.2 | CONFIRMED | `BallEstimate` is Lemma 2.2 with A_*=2, a centred ball, rank ≤ m ≤ hN, and constant c1 = 1+4(8πe+12), as the docstring says. It is implied by Lemma 2.2 as stated in the paper. | no |
| F13 | Fact 5 = the short-vector catalogue bound from Step 3 of the proof of [Bl, Thm 3.1] | UNVERIFIABLE | `CatalogueEstimate` (DualInputs.lean) is a general dual-lattice counting statement. It is consistent with the paper's attribution of Lemma 2.7. Blackthorn's text was not available to compare. | cosmetic |
| F14 | "The last two follow from results that Blackthorn proves in Lean [BlLean]; we have not connected the two formalizations." | OVERCLAIM | (i) The paper's own Earlier work is hedged: "Blackthorn reports that his Lean supplement formalizes … we have not replayed it". (ii) The derivation of facts 4–5 from BlLean is not machine-checked. Its only stated support is the AI review in the next sentence. (iii) Read literally, it conflicts with Earlier work: "Lemma 2.7 applies a step inside the proof of [Bl, Thm 3.1] to arbitrary rational subspaces; that use is not covered by [BlLean]". Fact 5 is that Step-3 bound. The conflict goes away once one sees that Lean derives Lemma 2.7 for arbitrary W from facts 3 and 5 (`toLatticeFacts.cheap_classes := D2.cheap_classes b.D b.dual_vol b.catalogue`), but the text does not say this. The same sentence appears in README line 69. | **yes** |
| F15 | A separate AI review, not machine-checked, found that "the true heights of integer lattices satisfy all five facts" given Stuhler, the volume identities and Blackthorn's Lean results | UNVERIFIABLE / IMPRECISE | The review record is not among the inputs. "Heights" is Lean vocabulary and is not defined in the paper. Facts 4 and 5 (`BallEstimate`, `CatalogueEstimate`) do not mention H, so "the heights satisfy" them is loose. The likely intended meaning is that all five facts hold when H is the true squared covolume. | cosmetic |
| F16 | Lean records the unconditional statement of Thm 1.2 as a proposition, without proof | CONFIRMED | `def LocalCountStatement : Prop := ∃ C : ℝ, LocalCountBound C` ("The paper proves it; this formalization does not"). | no |
| F17 | Formal Thm 1.1, Cors 1.5, 1.6, 1.7, 1.10 take the conclusion of Thm 1.2 as hypothesis, so they hold under the five facts | CONFIRMED | `recovery_of_local`, `recovery_bernoulli_of_local`, `recovery_replacement_of_local`, `prediction_of_local`, `count_iff_predict`, `random_signs_of_local` and `adaptive_hadamard_of_local` all take `hC : LocalCountBound C`. The ⇒ direction of Cor 1.6 (`predict_of_count`) and `completionProb_le` are unconditional, which is consistent with the claim. Cor 1.10's formal constant K' depends on C, which is absolute in the paper. | no |
| F18a | Route: Lemma 5.1 without projections, by Parseval and Cauchy–Schwarz | CONFIRMED | `L1/Distance.lean` header: "phrased with the expansion n x = ∑⟨x,h_j⟩h_j and Parseval, so no orthogonal-projector API is needed"; it uses `Finset.sum_mul_sq_le_sq_mul_sq`. | no |
| F18b | Route: coordinate step in Lemma 2.9 from Stuhler | CONFIRMED | `Height.lean` `H_inf_coord_le` / `ldet_coord` derived from `submod` and `coord`. This replaces the coarea/contraction step in the paper's proof (lines 274–276). | no |
| F18c | Route: entropy inequalities in finite form | CONFIRMED | `Level.Entropy.FinProb.*`. | no |
| F18d | Route: in Lemma 3.2's proof, pointwise AM–GM replaces a Cauchy–Schwarz | CONFIRMED | Paper line 373 uses "By Cauchy–Schwarz"; Lean `CostM7.lean:404` `m7_amgm` ("AM-GM, termwise"). | no |
| F18e | Route: Thm 4.1 uses a shorter dyadic schedule of stages | UNVERIFIABLE (not fully checked) | `L4/RowsCore.lean` `exists_dyadic` and `L4/Sched.lean` are present. I did not compare the stage schedule with the paper's to confirm "shorter". | cosmetic |
| F18f | Route: Section 5 splits at d=n²/log⁶n and uses a recursion over decreasing sums | CONFIRMED | `L4/Combine.lean`: "split d (log n)^6 ≤ n²". `L4/Rec.lean` recursion on width via `Fa a m = ∑_{i<⌈m/2⌉} a_i` (partial sums of the decreasing distance lists). | no |

## 3. README: "What is new", "Earlier work", "Paper and verification"

| ID | claim (README line) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| W1 | Row 1, earlier: Blackthorn at most exp(O(N)) (25) | CONFIRMED | Line 63. | no |
| W2 | Row 1, this paper: ≤ exp(O(d/log n)) Hadamard matrices within d of a sign matrix, n≤d≤n² (Thm 1.2) (25) | GAP (minor) | Thm 1.2 requires n≥2. The cell omits it, though log n signals it (the bound is undefined at n=1). | cosmetic |
| W3 | Row 2, earlier: Kline (2019) expects recovery after O(N) random entries are deleted (26) | CONFIRMED | Earlier work: "[Kl] shows that one can expect to recover a Hadamard matrix after O(n²/log n) of its entries are deleted at random". | no |
| W4 | Row 2, this paper (Thm 1.1) (26) | CONFIRMED | As A2. | no |
| W5 | Row 3, earlier: "None known to us" (27) | GAP (novelty wording) | The paper's "We are not aware of …" list (line 201) does not include a lower bound for fixed distinguishing sets, so this novelty claim has no counterpart in the paper. A trivial upper bound, n(n−1)+1 cells (n−1 rows plus one entry), follows from line 61 ("any n−1 rows determine the last one up to sign"). | cosmetic |
| W6 | Row 3, this paper (Prop 1.3) (27) | CONFIRMED | As A10. | no |
| W7 | Row 4, earlier: querying all n²; Hegedűs–Moshkov "gives only O(n⁴/log³n)" (28) | IMPRECISE | Rem 7.3 gets O(n⁴/log³n) by feeding eq:adapt for H_n into Hegedűs–Moshkov, and eq:adapt for H_n is established via Thm 1.2 (proof of Cor 1.10). So the figure is not an earlier result: it is the general bound combined with this paper's Thm 1.2. The baseline (querying all n²) is unaffected. Row 6 has the same issue more mildly: the paper says "when combined with the estimates of Remark 7.3". | cosmetic |
| W8 | Row 4, this paper (Cor 1.10) (28) | CONFIRMED | As A11. | no |
| W9 | Row 5, earlier: Blackthorn asks whether ≥ exp(cN) for infinitely many n (29) | CONFIRMED | Line 63: "Blackthorn asks whether log\|H_n\| ≥ cn²/log n for infinitely many n [Bl §6]". | no |
| W10 | Row 5, this paper: "Along any infinite set of orders, there are exp(o(N)) Hadamard matrices exactly when …" (29) | GAP | Cor 1.6 is stated only for "an infinite set of orders n with H_n≠∅". The abstract carries this condition ("at which such matrices exist") but the row drops it. At orders with no Hadamard matrix the left side is vacuously true and "a uniformly random Hadamard matrix" is undefined. | **yes** |
| W11 | Row 6, earlier: Hegedűs–Moshkov via Bshouty Lemma 3 gives O((pℓ)²/log(2+pℓ)) under our hypothesis, p≤1/2 (30) | CONFIRMED (see W7 note) | Earlier work and Rem 7.3. The omitted "at least three codewords" does not change an O-bound (for \|X\|=2 one query suffices, and pℓ is bounded below under eq:adapt). | no |
| W12 | Row 6, this paper: O(pℓ) (Thm 1.9) (30) | CONFIRMED | Thm 1.9. | no |
| W13 | Row 7, earlier: Bshouty Thm 8 O(t4^t log m) deterministic (31) | CONFIRMED | Line 627 (his bound is nonadaptive, so it also bounds adaptive cost). | no |
| W14 | Row 7, this paper: O(t2^t log m) deterministic adaptive (Cor 7.5) (31) | CONFIRMED | Cor 7.5. | no |
| W15 | Paragraph: sampling hypothesis of Thm 1.9 (33) | CONFIRMED | As A12. | no |
| W16 | Decision-tree bound holds for t≥1, m≥2 (33) | CONFIRMED | Cor 7.5. | no |
| W17 | For 1≤t≤m/2 within a factor O(t) of the lower bound Ω(2^t log m) (33) | CONFIRMED | Line 627: lower bound 2^{t−1}log₂(m−t+1) ≥ 2^{t−2}log₂m for 1≤t≤m/2. Check: (m/2+1)² ≥ m. "In this range Corollary 7.5 reduces the gap … to a factor O(t)". | no |
| W18 | Same count known, even nonadaptively, for ≤t-variable functions (Bshouty–Costa) (33) | CONFIRMED | Line 184 and line 627 ([BC, Thm 1]). | no |
| W19 | BHZ: 2^{5.83t}+2^{2t+o(t)}log m (det.), Õ(4^t)+2^t log m (rand.) (33) | CONFIRMED | Lines 201 and 627. | no |
| W20 | Ours smaller when log m ≪ 2^t/t; randomized smaller when log m ≫ 2^t·poly(t) (33) | CONFIRMED | Line 627. Arithmetic: t2^t log m ≪ 4^t iff log m ≪ 2^t/t. If log m ≫ poly(t)2^t, the randomized bound is ≈ 2^t log m < t2^t log m. These are comparisons up to constants. | no |
| W21 | Running time not considered; no efficient decoder (33) | CONFIRMED | Line 72 ("the proof gives no efficient decoder"), line 176, line 627. | no |
| W22 | "The main results are formalized in Lean 4 with Mathlib." (35) | CONFIRMED | Qualified by the next two sentences. | no |
| W23 | Thm 1.9 and decision-tree application in full, as are Props 1.3 and 5.2 (35) | CONFIRMED | As F3–F6. | no |
| W24 | "The local counting theorem and its consequences are verified conditional on five …" (35) | OVERCLAIM | Same as A17 (Rem 1.8 is not formalized). | **yes** (same fix as A17) |
| W25 | No unfinished proofs; only standard axioms (35) | CONFIRMED | As F2. | no |
| W26 | Lattice inputs are Blackthorn's and rest on LRR, Stuhler, RSD, Banaszczyk (37) | CONFIRMED | Earlier work (line 201). | no |
| W27 | Entropy inequalities for sums are classical (37) | CONFIRMED | Line 201 (Tao). | no |
| W28 | The paper says which step of Bl Thm 3.1 it applies to arbitrary rational subspaces (Lemma 2.7, "checked by reconstruction"); not covered by Blackthorn's Lean files (37) | CONFIRMED / UNVERIFIABLE | Line 201 and the Lemma 2.7 header "[Bl, Theorem 3.1, Step 3]". "Checked by reconstruction" does not appear in the paper and is not supported by the inputs. It could more usefully say that Lean derives Lemma 2.7 from facts 3 and 5 (see F14). | cosmetic |
| E1 | Blackthorn proved exp(O(n²/log n)) (43) | CONFIRMED | Line 63. | no |
| E2 | Not refereed; hosting record quote (43) | CONFIRMED | Verbatim from line 201. | no |
| E3 | Paper relies on Blackthorn's lattice results and determinant-potential method (43) | CONFIRMED | Section 2 and Method. | no |
| E4 | "Blackthorn reports a Lean formalization of Sections 2 to 5 of his preprint, which we have not replayed" (43) | IMPRECISE | Paper: "every numbered result of Sections 2–5 … except Remarks 2.5, 3.2 and 4.5". The README drops the exceptions. | cosmetic |
| E5 | Our Lean does not use it; takes the facts as hypotheses; not yet connected (43) | CONFIRMED | `Assemble.lean`: "Imports only packages … (no … Blackthorn)". | no |
| E6 | "Bshouty's survey … gives the earlier deterministic decision-tree bound … and credits a general bound to Hegedűs and Moshkov" (43) | CONFIRMED (content); "survey" UNVERIFIABLE | The bibliography lists [Bs] as a preprint. Whether it is a survey cannot be checked offline. | cosmetic |
| E7 | Link list (45) | CONFIRMED | Every URL/DOI matches the paper's bibliography entries (Bl, BlLean, Bs, BHZ, FJZ, LRR, RSD, OW, Kl). Not fetched. | no |
| P1 | Section map (50–52) | CONFIRMED | Section headings: 2 Lattice facts, 3 One-level inequality, 4 Row bound, 5 Proof of Thm 1.2, 6 Consequences, 7 Adaptive. | no |
| P2 | Status row 1: AI reviews plus a second-model-family examination (56) | UNVERIFIABLE | These are process records, not inputs. Consistent with "Role of AI". | cosmetic |
| P3 | Status row 2: Thm 1.9, Lemma 7.4, Cor 7.5, Props 1.3, 5.2 formalized in full (57) | CONFIRMED | As F3–F6. | no |
| P4 | Status row 3: Thm 1.2 conditional on five facts (58) | CONFIRMED | As F8. | no |
| P5 | No `sorry`; standard axioms; "The CI workflow checks both on every change to the formalization" (60) | CONFIRMED (minor overstatement) | `lean.yml` strict placeholder grep (with no `ALLOW_SORRY` file present) and axiom audit. It triggers only on pushes to `main` or `lean` that touch `lean/**` (plus manual dispatch), not on every change on every branch. | cosmetic |
| P6 | "In full" bullet (61) | CONFIRMED | Identical in content to F3–F6. | no |
| P7 | `local_count_of_inputs`: five facts imply Thm 1.2 (62) | CONFIRMED | As F8. | no |
| P8 | Facts 1–5 list (63–67) | CONFIRMED with F9 caveat | Matches the `AllInputs` fields one-to-one. The F9 "determinant"/squared-covolume imprecision carries over. In item 3, "its dual" now points across list items to item 2. | cosmetic |
| P9 | "Facts 4 and 5 follow from results that Blackthorn proves in Lean …" (69) | OVERCLAIM | Same as F14. | **yes** (same fix as F14) |
| P10 | AI review sentence (69) | UNVERIFIABLE / IMPRECISE | Same as F15. | cosmetic |
| P11 | `LocalCountStatement` recorded without proof (69) | CONFIRMED | As F16. | no |
| P12 | Consequences bullet (70) | CONFIRMED | As F17. Its exact list is what A17/W24 should match. | no |
| P13 | Changes of route (71) | CONFIRMED | Word-for-word the same content as main.tex line 636; see F18a–f (F18e not fully checked). | no |
| P14 | Build instructions (74) | CONFIRMED (not run) | `lakefile.toml` default target `LocalCount`; `LocalCountAudit.lean` is a list of `#print axioms`. | no |
| P15 | "No result depends on a numerical computation." (76) | CONFIRMED | The paper contains no computational step. Constants such as K=1250/1188 are proved. | no |
| P16 | Author/AI sentence; "No independent human expert has examined the proofs." (78) | CONFIRMED | Matches "Role of AI" (line 639). | no |

## Coverage

- Checkable claims identified: 92 (abstract A0–A17: 18; Formal verification F1–F18f: 23; README W1–W28, E1–E7, P1–P16: 51). The consistency checks A0 (abstract against README intro) and P13 (route list in README against paper) are included in these counts.
- Checked: 92 of 92. Partial items: F18e ("shorter" dyadic schedule: the Lean schedule was located but not compared stage by stage with the paper's), F13/E6/A14/W13 (consistent with the paper, but the external sources — Blackthorn's preprint and Lean, Bshouty — were not available offline), P2/F15/W28 (rely on review records that are not inputs).
- Not reached: none. Out of scope and not examined: the "Role of AI" paragraph (except for P16 consistency), the README TBD placeholders, and every intro paragraph other than those used as evidence.

## Suggested replacement wording (must-fix items)

**MF1 (A17 abstract; README line 17; README line 35 = W24): "its consequences".**
- Abstract and README intro: "The local counting theorem and its consequences are formally verified conditional on …" → "The local counting theorem and its main consequences are formally verified conditional on …".
- README line 35: "The local counting theorem and its consequences are verified conditional on …" → "The local counting theorem and its main consequences (Theorem 1.1 and Corollaries 1.5–1.7 and 1.10) are verified conditional on …".
- Alternative that keeps the abstract unchanged: formalize Remark 1.8. It is a short Hoeffding-plus-union-bound argument on top of `LocalCountBound`.

**MF2 (F14 main.tex line 634; README line 69 = P9): provenance of facts 4–5.**
- main.tex: "The last two follow from results that Blackthorn proves in Lean~\cite{BlLean}; we have not connected the two formalizations." → "The last two follow from results that Blackthorn reports proving in Lean~\cite{BlLean}; we have not replayed that formalization or connected it to ours. Our formalization derives Lemma~\ref{lem:cheap}, for arbitrary rational subspaces, from the dual volume identity and the catalogue bound."
- README line 69: "Facts 4 and 5 follow from results that Blackthorn proves in Lean; we have not connected the two formalizations." → "Facts 4 and 5 follow from results that Blackthorn reports proving in Lean; we have not replayed that formalization or connected it to ours. Lean derives Lemma 2.7, for arbitrary rational subspaces, from facts 3 and 5."

**MF3 (W10, README line 29, row 5).** "Along any infinite set of orders, there are …" → "Along any infinite set of orders at which Hadamard matrices exist, there are …".

## Cosmetic items (optional, minimal)

- F9/P8: "the determinant $H(V)$" → "the squared covolume $H(V)=(\det(V\cap\Z^m))^2$" (or "the Gram determinant").
- F10: in the paper list, write "the volume identity for the projection … ; the volume identity for its dual" so there are five items.
- F15/P10: "found that the true heights of integer lattices satisfy all five facts" → "found that all five facts, as stated in Lean, hold when $H$ is the true squared covolume".
- F13: none needed unless the Step-3 match with Blackthorn's text is checked.
- F18e: confirm "shorter" or drop the word.
- W2: add "and $n\ge2$" to row 1.
- W5: either add Proposition 1.3 to the paper's "We are not aware of …" sentence, or change the cell to "None known to us beyond querying $n^2-n+1$ cells ($n-1$ rows and one entry)".
- W7: "the general bound of Hegedűs and Moshkov gives only …" → "the general bound of Hegedűs and Moshkov, even combined with Theorem 1.2, gives only …".
- W28: replace "checked by reconstruction" with "derived in Lean from facts 3 and 5", or drop it.
- E4: add "except three remarks" after "Sections 2 to 5".
- E6: "Bshouty's survey" → "Bshouty's paper", unless "survey" is confirmed.
- P5: "on every change to the formalization" → "on every push to `main` or `lean` that changes the formalization".
- P2: no change; the claim relies on review records outside these inputs.

```
STAGE: LATE-STATEMENTS
MUST-FIX: 3
COSMETIC: 14
COVERAGE: 92/92
VERDICT: FIXES-NEEDED
```

Must-fix count is by finding: MF1 affects 3 locations (abstract, README intro, README line 35), MF2 affects 2 (main.tex line 634, README line 69), MF3 affects 1. The cosmetic count is the 14 non-CONFIRMED, non-must-fix rows: F9, F10, F13, F15, F18e, W2, W5, W7, W28, E4, E6, P2, P5, P8-item-3. P10 is a duplicate of F15 and is counted once.
