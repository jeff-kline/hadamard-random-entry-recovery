# Cold statement-fidelity audit, L0b (Sections 2–3 interface + Corollary 1.7)

Auditor: cold fidelity agent, 18 Dec 2026. Read-only except this file. No Lean run (not installed; CI typechecks, all bodies `sorry`).

Inputs read in full: paper/main.tex lines 56–375 and 377–489; Lean `Level/Defs.lean` (258 lines), `Level/Statements.lean` (133), `RandomSigns.lean` (61), `LocalCount/Defs.lean` (98); Blackthorn 2612.00850v1 lines 380–490 (potential, Stuhler, largest minimizer, nesting, weak stability of Q and Λdual) and 527–612 (Theorem 3.1 Step 3, the cheap catalogue). Mathlib spot checks in the pinned source: `Submodule.mkQ` (LinearAlgebra/Quotient/Defs.lean:231), `Finset.powersetCard` and `card_powersetCard` (Data/Finset/Powerset.lean:198, 212), `Real.rpow_def_of_neg` (Pow/Real.lean:96), `Real.zero_rpow` (Pow/Real.lean:130).

I formed the judgements below before reading `latticefacts-map.md`. The comparison is in Section 5.

Coverage: 10 propositional `LatticeFacts` fields (plus 5 data fields), 35 Level definitions, 5 RandomSigns definitions, 8 statements. All 58 checked; none skipped. Section 4 (row bound) was out of scope. One interface remark about it is in Section 6.

---

## 1. `LatticeFacts` fields

Intended interpretation: `Sub m` = ℚ-subspaces of ℚ^m. These correspond one-to-one with rational subspaces of ℝ^m (V ↦ V ∩ ℚ^m, inverse ℝ-span). The correspondence keeps dimension, ∩, +, orthogonal complement and Λ(V) = V ∩ ℤ^m. `ldet V = log det Λ(V)`, `Phi R W = Φ_R(W)`, `U R W = U_R(W)`, and m₀, C_ν are as in Lemma 2.7.

| ID | claim (field) | outcome | evidence | must-fix? |
|---|---|---|---|---|
| F1 | `ldet_bot`: ldet ⊥ = 0 | TRUE; equal | the paper's convention det{0}=1 (Notation; Bl l.430) | no |
| F2 | `ldet_nonneg`: 0 ≤ ldet V | TRUE; equal | Λ(V) has an integral basis, so its Gram determinant is a positive integer and det ≥ 1. Stated in the proof of Lemma 2.3 and in Bl l.432 | no |
| F3 | `ldet_coord`: ldet(V ⊓ E_J) ≤ ldet V for all V, J | TRUE; equal to one step in the proof of Lemma 2.9 | Proof for general V: let p be the coordinate projection onto [m]∖J. Then ker p ∩ V = V ∩ E_J, and Λ(V∩E_J) = Λ(V) ∩ (V∩E_J) is saturated. Quotient coarea gives det Λ(V) = det Λ(V∩E_J)·det πΛ(V). On V we have p = p∘π, p is injective on π(V), and ‖p‖ ≤ 1, so det πΛ(V) ≥ det pΛ(V) ≥ 1 because pΛ(V) ⊆ ℤ^{[m]∖J}. The paper uses exactly this with V = U′, where U′ ⊆ E_K makes p_{K∖J} and p_{[m]∖J} agree. Edge cases: J = ∅ gives ldet ⊥ = 0 ≤ ldet V, consistent with F2; J = univ is trivial. This is a fact the paper PROVES, here ASSUMED (provenance, not strength) | no (disclosure only) |
| F4 | `Phi_le`: R ≥ 1, V ≤ W ⇒ Φ_R(W) ≤ P_R(V) | TRUE; equal | Φ is the minimum (Lemma 2.3(a)) | no |
| F5 | `U_le`: U_R(W) ≤ W | TRUE; equal | Lemma 2.3(a) | no |
| F6 | `pot_U`: P_R(U_R(W)) = Φ_R(W) | TRUE; equal | U is a minimizer (Lemma 2.3(a)) | no |
| F7 | `U_largest`: every minimizer V ≤ W lies in U_R(W) | TRUE; equal | Bl l.452–454: by (3.1), minimizers are closed under sums, so a unique largest minimizer exists. This is the meaning of "largest" in Lemma 2.3(a). Holds at R = 1 as well, since Stuhler's inequality does not involve R | no |
| F8 | `U_mono`: W′ ≤ W ⇒ U_R(W′) ≤ U_R(W) | TRUE; equal | Lemma 2.3(b); Bl l.454–458 (submodularity argument). Not derivable from F1–F7, which carry no submodularity, so it is correctly a field | no |
| F9 | `quot_count`: R ≥ 1, 1 ≤ r² ≤ m, normSq ≤ r² on F, differences in S ⇒ #classes of F mod U_R(S) ≤ exp(c₁(r²/R²)log(3mR²/r²)) | TRUE; equal to Lemma 2.4 | Classes mod U equal the number of projections onto S∩U^⊥: U ⊆ S (F5) gives the orthogonal splitting S = U ⊕ (S∩U^⊥) over ℚ, since the dot product is anisotropic. A difference d ∈ S has zero (S∩U^⊥)-component iff d ∈ U. The bound is the paper's proof (Lemma 2.2 with N=r², h=m/r² ≥ 1, D=R ≥ 1, A*=2), and c₁ matches. The bound is positive (log(3mR²/r²) ≥ log 3), so the max(1,·) in Lemma 2.2 is absorbed. Edge cases: F = ∅ gives 0; r² = m is allowed; m = 0 is vacuous; R = 1 is valid because Lemma 2.2 needs only D ≥ 1. This is a short paper deduction (from Lemma 2.2 and Lemma 2.3(c)) taken as a field | no (disclosure only) |
| F10 | `cheap_classes`: m ≥ m₀, 2 ≤ R ≤ 2log²(3m) ⇒ #classes mod orth(U_R(W)) of {x ∈ box m m : normSq x ≤ m, x R-cheap on W} ≤ exp(C_ν m^{2/5} log⁴(3m)) | TRUE; equal to Lemma 2.7 | Classes mod orth U are the same as values of π_U x, hence the same as values of Rπ_U x since R ≠ 0; these lie in the catalogue 𝒞_R(W) of size ≤ e^{ν_m}. Conversely, the only use of Lemma 2.7 (proof of Prop 3.1, "largest class of the value Rπ_{U_J}x_ℓ") needs only the number of values. `box m m` loses nothing: normSq ≤ m forces \|x_i\| ≤ √m ≤ m. The thresholds log m/10 and ⌊m^{1/10}⌋ match the paper's definition and Bl l.528–530. The catalogue size matches Bl l.606 with K = 1. The set is a function of (m,R,W), so "determined by (m,R,W)" holds automatically | no |

Data fields `ldet`, `Phi`, `U`, `m0`, `Cnu` are unconstrained except by F1–F10. Since the intended model satisfies all ten fields, `LatticeFacts` is inhabited (classically, given Blackthorn's results), so no downstream theorem is vacuous through the interface.

Derived facts the paper uses. I checked that each follows from the fields:
- Φ_R(W′) ≥ Φ_R(W) for W′ ≤ W: from F4 + F6 + F5.
- −dim U·log R ≤ Φ ≤ 0: from F4 with V = ⊥ and F1; then F6 + F2.
- Lemma 2.9: from F4, F6, F2, F3 and linear algebra (dim(U′∩E_J) ≥ r − |K∖J|). The proof needs √R > 1, which follows from R > 1.
- Lemma 2.10: Φ(W_S∩E_J) is monotone in [−|J|log R, 0] because dim U ≤ dim E_J = |J|, and dim U is monotone (F8).
- Lemma 3.2 uses F8, F9 and Lemma 2.5. Prop 3.1 uses F8 and F10.

Lemma 2.3(c) (weak stability) is not a field and is not needed outside F9. That is correct.

**Cheating check.** No field contains the conclusion of Lemma 2.9 or 2.10. F3 is the main lattice step of Lemma 2.9 but not its conclusion: the dimension count, the minimality at √R and the use of Φ_R(V∩E_J) remain to be proved. No field quantifies over rows, realizations or laws, so nothing in the interface can smuggle A into μ.

Field strength. No field is stronger than the corresponding true lattice statement. Two fields, F3 and F9, are facts the paper derives rather than imports. Taking them as hypotheses is legitimate, but any "formalized" claim must say "modulo `ldet_coord` and `quot_count`". The Defs.lean header discloses F3 and lists Lemma 2.4 among the fields. It does not say that Lemma 2.4 is a paper deduction (see change C2).

fields_true: 10/10. fields_stronger_than_paper: 0.

---

## 2. Definitions

| ID | Lean def | outcome | evidence / edge cases | must-fix? |
|---|---|---|---|---|
| D1 | `Vec`, `Sub`, `IVec`, `toVec` | equal | rational-subspace model, as described in Section 1 | no |
| D2 | `orth` | equal | ⨅_{u∈U} ker⟨u,·⟩; `dotLin u` = Σ u_i·proj_i | no |
| D3 | `perp` | equal | ker⟨x,·⟩ | no |
| D4 | `E` | equal | ⨅_{i∉J} ker proj_i, i.e. supp ⊆ J; E univ = ⊤ and E ∅ = ⊥ | no |
| D5 | `dim` | equal | finrank | no |
| D6 | `normSq` | equal | Σ x_i² | no |
| D7 | `idist` | equal | Hamming distance | no |
| D8 | `box` | equal | [−b,b]^m | no |
| D9 | `classesMod` | equal | the card of the image in the quotient is the number of classes. See F9 and F10 for the projection equivalence | no |
| D10 | `c1` | equal | 1+4(8πe+12) | no |
| D11 | `pot` | equal | ldet V − dim V·log R | no |
| D12 | `CheapWith` | equal | both conditions match the paper's definition. The range 2 ≤ R ≤ 2log²(3m) is moved to the lemma hypotheses, which is harmless | no |
| D13 | `RowProblem` | equal | m ≥ 2, t ≤ m, G symmetric, h sign, u ≥ 1. u is in ℕ, while the paper says only "cap u ≥ 1". Every cap the paper actually uses is an integer (Section 5 caps are Hamming distances, min(a_{l+1},m) and min(b_{l+1},l)), so nothing is lost | no |
| D14 | `IsRealization` | equal | sign rows, AAᵀ = G, dist ≤ u | no |
| D15 | `signVecs` | equal | {±1}^m | no |
| D16 | `K` | equal | 𝒦_i(S), with the anchor rows passed as a parameter `a`; only `a j` for j ∈ S is read | no |
| D17 | `chg` | equal | Int division, but x − h ∈ {−2,0,2} for sign vectors, so the division is exact whatever the rounding convention. It is only applied to x ∈ C_i ⊆ 𝒦_i (i ∉ S), with h a sign vector | no |
| D18 | `Zset` | equal | {0} ∪ {chg x h_i : i ∉ S, x ∈ C_i} | no |
| D19 | `Rep`, `Rep.val`, `Rep.part` | equal | σ_ℓ ∈ Bool ↦ ±1; b_I = Σ_{ℓ∈I} | no |
| D20 | `reps` | equal | all σ ∈ Bool^k and all z ∈ Z^k (so repetitions and both signs are allowed; z_ℓ = 0 is allowed since 0 ∈ Z), filtered by ‖val‖² ≤ ku | no |
| D21 | `Ysums` | equal | 0 ∈ 𝒴_k (all z_ℓ = 0); for k = 0, 𝒴_0 = {0} | no |
| D22 | `Hk` | equal | log\|𝒴\|/(ku). \|𝒴\| ≥ 1, so Hk ≥ 0. The x/0 = 0 case arises only for k = 0, which is excluded by k ≥ 1 and u ≥ 1 | no |
| D23 | `Law` | equal | finite probability vector on Finset (Fin m) | no |
| D24 | `Law.meanCard` | equal | E\|J\| | no |
| D25 | `Law.prob` | equal | Σ indicator·weight | no |
| D26 | `WS` | equal | ⨅_{j∈S} a_j^⊥; W_∅ = ⊤ | no |
| D27 | `roundBad` | equal | i ∉ S and P_μ(not cheap on W_S ∩ E_J) > ε | no |
| D28 | `roundStep` | equal | inserts the least bad index (min′); identity when there is none | no |
| D29 | `round` | equal | Iterating t times reaches the paper's terminal S. Every non-fixed step inserts a new index, at most t − \|S₀\| insertions are possible, and once a step does not insert, every later step is the identity. If S becomes univ, roundBad is empty | no |
| D30 | `outLists` | equal | x ∈ C_i with the S′-anchor equations and P_μ(cheap on W_{S′}∩E_J) ≥ 1−ε. Defined for all i, but `Zset P S′ C′` reads only i ∉ S′ | no |
| D31 | `TypeT` | equal | a nonempty set of admissible reps with injective values is the same as (F, one representation of each y ∈ F). Finite, because reps ⊆ `reps Z k u` | no |
| D32 | `TypeT.rate` | equal | \|reps\| = \|F\| by injectivity | no |
| D33 | `TypeT.V` | equal | span of differences within the class F_{I,b} | no |
| D34 | `TypeT.Good` | equal | "∀ ρ ∈ reps, with b = ρ.part I" is the same as "every nonempty class"; \|I\| ≤ 2βk | no |
| D35 | `TypeDist` | equal | finite support, nonnegative weights summing to 1. P(bad) and E rate are computed over the support | no |
| D36 | `restr` | equal | Matrices that are false off M are in bijection with {±1}^M for fixed M, so there are 2^s patterns | no |
| D37 | `patterns` | equal | P_M: an attainable σ corresponds to an element of the image | no |
| D38 | `uniquePatterns` | equal | patterns with exactly one Hadamard preimage, i.e. U_M | no |
| D39 | `completionProb` | equal (for s ≤ n²) | Σ_M \|P_M\| / (C(n²,s)·2^s), where card(univ : Finset (Fin n × Fin n)) = n·n = n². For s > n² it is 0/0 = 0, but it is never used there because s = ⌈qn²⌉ ≤ n² | no |
| D40 | `uniqueCompletionProb` | equal | the unconditional probability of exactly one completion | no |

---

## 3. Statements

| ID | Lean statement | outcome | evidence | must-fix? |
|---|---|---|---|---|
| S1 | `fibres` | equal | Lemma 2.5. b ∈ ℕ loses nothing: integer entries ≤ b means entries ≤ ⌊b⌋, and the M8 use has b = ⌊√m⌋ with 2b+1 ≤ 3√m. True; uses no field | no |
| S2 | `rank_coord_ext` | equal | Lemma 2.9 with R > 1. w, d₀ ∈ ℕ loses nothing: apply it with ⌊w⌋ and ⌊d₀⌋, since 2(⌊w⌋+⌊d₀⌋) ≤ 2(w+d₀); the M6 use has a real d₀ = km^{4/5}. Provable from F2, F3, F4, F6 (Section 1) | no |
| S3 | `anchors_fixed_law` | equal | Lemma 2.10, same hypotheses (m ≥ 2, R range, 0<ε<1, any S₀, arbitrary integer rows) and the same bound. Proof needs log m > 0 and ⌊m^{1/10}⌋ ≥ 1 (both hold for m ≥ 2) and log R > 0 | no |
| S4 | `entropy_experiment` | stronger (benign) | Lemma 3.2. Lean quantifies over arbitrary integer anchor rows `aS` with C_i ⊆ 𝒦_i(S); no realization is required. The paper's proof of Lemma 3.2 uses only that the summands have support ≤ u (‖y‖₁ ≤ ‖y‖₂² ≤ ku, ‖b_I‖₁ ≤ 2βw), never the anchor equations, so the generalization is still true by the same proof. Not vacuous: for every a₀ the hypotheses are met by large m (k=1, u=⌈m^{9/10}⌉, a ≈ 1+0.1 log m), and a ≥ a₀ forces m ≥ e^{10(a₀−1)}, so "m ≥ m₀" is implicit, as in the paper. Not trivial: C₃a^{−1/3} → 0, while rates can be ≈ a. The `let`s for w, a, R = 2a², β = a^{−3}, d₀ = km^{4/5}, c = ⌊e^{a/2}⌋, the permitted set and P = H_{kc} all match. The exponents `a ^ (-(1:ℝ)/3)` = a^{−1/3} etc. are rpow with a ≥ a₀ > 0 for the prover's a₀ | no |
| S5 | `law_exists` | stronger (benign) | This is Lemma 3.3: its hypothesis is, syntactically, S4's conclusion for the same (P,S,C,k) with the same R, β, d₀, c, w, a and permitted bound, and Θ uses C₁ = C₃+1. It omits a ≥ a₀, u ≥ m^{9/10} and C ⊆ 𝒦, and it is still true without them. ∅ is always permitted. The minimax argument needs only finiteness. Θ − (hyp RHS) = a^{−1/3}(P+1) ≥ 0, because P ≥ 0 and a^{−1/3} ≥ 0 for every real a (zero_rpow gives 0 at a=0; rpow_def_of_neg gives \|a\|^{−1/3}cos(π/3) > 0 for a<0). The strict inequality on the support then yields the contradiction. If β ≥ 1 and large types exist, the hypothesis is refuted by a point mass, so the statement holds vacuously in that case. If β < 0 the conclusion is trivial | no |
| S6 | `one_level` | equal | Prop 3.1. Quantifier order: ∃ a₀ C₂, then ∀ m t P k (hypotheses, with a ≥ a₀), then ∀ S aS C (C_i ⊆ 𝒦_i(S)), then ∃ μ (E\|J\| ≤ 3e·m·e^{−a/4}), then ∀ A (IsRealization, A = aS on S). So μ is chosen after the data and before A, and cannot depend on A. `aS` carries junk values off S that μ may read. That is harmless: K reads only j ∈ S, and the statement is equivalent to the paper's, since given the paper's form one sets aS := A on S and 0 elsewhere. The round uses the true rows A, as in the paper. The three conclusions match (|S′∖S| bound; a_i ∈ C′_i; inequality (2)). Claim 2 holds because t iterations reach the terminal set. Not trivial for large C₂ (|S′∖S| ≤ t ≤ m while C₂·m·a^{−4}/log m = o(m)), and not satisfiable by a trivial μ (a point mass at ∅ reduces claim 3 to H_k(C) ≲ H_{kc}(C), which is the real content). R = 2a² ≤ 2log²(3m) holds because a ≤ 1+0.1 log m | no |
| S7 | `completionProb_le` | stronger (benign) | The pigeonhole upper bound of Cor 1.7, for every s ≤ n² rather than s = ⌈qn²⌉. True: \|P_M\| ≤ \|𝓗_n\| and C(n²,s) > 0 | no |
| S8 | `random_signs_of_local` | stronger (benign) | Cor 1.7 with C′ = 2C, the value given by the proof of Thm 1.1 (paper l.452; the union-bound step needs exactly q ≥ 2C/log n). Conjunct 1 and 2: the two-sided bound, equal. Conjunct 3: (1−δ)p_n ≤ P(exactly one), equivalent to the conditional form because p_n ≥ 2^{−s} > 0 when 𝓗_n ≠ ∅ (every M has \|P_M\| ≥ 1). Conjunct 4: p_n ≤ exp(CN_n − s log 2), which implies the paper's p_n ≤ exp(−(2log2−1)CN_n) via s ≥ qn² ≥ 2CN_n (valid for any sign of C), and is true via Thm 1.2 at d = n² and conjunct 2. Log form omitted: for δ ≤ 1/2 it follows from conjuncts 1–2 by real analysis (θ ∈ [0, log₂(1/(1−δ))] and log₂(1/(1−x)) ≤ 2x on [0,1/2]), so no mathematical content is lost. The paper does claim it, though, so a reader comparing statement lists will find it missing (cosmetic C4) | no |

---

## 4. Suggested Lean changes

Must-fix: none.

Cosmetic and disclosure changes:
- C1 (disclosure, Defs.lean header and the docstring of `LatticeFacts.ldet_coord`). Keep the current note. Add: "Lemma 2.9 is formalized modulo this field."
- C2 (disclosure). The header lists Lemma 2.4 among the fields without saying that it is the paper's own two-line deduction from Lemma 2.2 and Lemma 2.3(c). Add that, and add "modulo `quot_count`" to any "Lemma 3.2 formalized" claim. Alternatively, later replace F9 by a Lemma 2.2 field plus a Lemma 2.3(c) field and prove Lemma 2.4. That is also the natural home for the Section 4 need noted in Section 6.
- C3 (optional, `one_level` and `entropy_experiment`). Make the independence from off-S rows syntactic: either take `aS : S → IVec m` (or `∀ j ∈ S`), or require `∀ j ∉ S, aS j = 0`. The current form is equivalent, but a reader has to work this out.
- C4 (optional, `random_signs_of_local`). Add the log-form conjunct to mirror the paper. One possible form:
  `δ ≤ 1/2 → 0 ≤ Real.logb 2 (card 𝓗) - s - Real.logb 2 (completionProb n s) ∧ Real.logb 2 (card 𝓗) - s - Real.logb 2 (completionProb n s) ≤ 2 * δ`.
  Alternatively, note in the docstring that it follows from conjuncts 1–2.
- C5 (optional, docstrings). State that the constants a₀, C₂, C₃ may depend on the `LatticeFacts` instance L (only through m₀ and C_ν in the intended instance). This matches "absolute" in the paper because m₀ and C_ν are absolute.
- C6 (optional). `law_exists` holds without a ≥ a₀ etc. (S5). That is fine; say so in its docstring so that nobody adds unneeded hypotheses later.

---

## 5. Comparison with the coordinator's `latticefacts-map.md` (read after the above)

Agreement:
- every field is true;
- the lower bound in Lemma 2.3(a) and the monotonicity of Φ are derived, not fields;
- Lemma 2.3(c) is used only inside `quot_count`;
- `quot_count` is a paper deduction kept as a field;
- `ldet_coord` needs the "modulo" disclosure;
- the law cannot depend on hidden rows through the interface;
- the quantifier order in `one_level` is correct.

Additions from this audit, not in the map:
1. The aS-junk-off-S remark (C3). The map's statement that "no field quantifies over anchors" is right, but in `one_level` itself μ may formally read aS j for j ∉ S. This is harmless (Section 3, S6).
2. `law_exists` and `entropy_experiment` are slightly more general than the paper and still true (S4, S5).
3. `random_signs_of_local` omits the log form and states a stronger last bound (S8).
4. The Section 4 interface gap (Section 6).

No disagreements.

---

## 6. Note beyond L0b scope

This is not a fidelity defect in the audited files. In the proof of Theorem 4.1, "The densest sums" for t′ < 1 uses Lemma 2.2 directly, with R₀ = 1 and U₀ = {0}, through weak stability of sublattices of ℤ^m. That is not obviously derivable from `quot_count`, because at R = 1 the minimizer U₁(W_S) can be nonzero (any det-1 subspace, e.g. coordinate lines in W_S).

The case t′ ≥ 1 does reduce to `quot_count` with S = W₀: after fixing Rπ_{U₀}, the differences lie in W₀ ∩ U₀^⊥, so classes and members coincide.

Also note: the opening-round anchor count in Section 4 says "by the proof of Lemma 2.10". The statement of Lemma 2.10 with ε = 1/2 gives the bound with an extra factor 2. That needs only a constant change.

A later tier should plan either a Lemma 2.2 field for D = 1 or a different count for t′ < 1.

---

```
FIDELITY-L0b
items: 58  equal: 54  weaker: 0  stronger: 4  different: 0
fields_true: 10/10  fields_stronger_than_paper: 0
must_fix: 0
verdict: ACCEPT
```
(The 58 items are 10 fields, 40 definitions and 8 statements. The 4 "stronger" items, S4, S5, S7 and S8, are benign generalizations that remain true.)
