# Cold examination: shorter dyadic schedule for Theorem 4.1 (L4-row-plan.md §5)

Inputs: `frozen/` files; SHA-256 of all four match `inputs.sha256` (checked with `shasum -a 256`).
Notation: ℓ = log m, A₀ = log(em/u) ∈ [1, 1+ℓ/10], b = 2^J with b ≤ ℓ < 2b, D = the schedule constant (≥ a₀ of Prop 3.1), C a constant depending on D and the lattice package.
Lemma numbering in main.tex: 2.2 ball, 2.3 potential, 2.4 quotient (`lem:quot`), 2.5 fibres, 2.7 cheap (`lem:cheap`), 2.9 rank, 2.10 anchors (`lem:anchors`).

## STAGE: INITIAL

**VERDICT: NOT-BROKEN**

### EVIDENCE (independent reconstruction from Prop 3.1, Lemmas 2.2–2.10 and the §4 proof)

**E1. Map to the manuscript.** Manuscript low stages (t' < 1) use T = D·t'^{-1/2} and output η ≍ t'^{-1/2}; setting r = t'^{-1/2} gives T = Dr, output O(r). Manuscript high stages (t' ≥ 1) use R₀ = 2e^{t'/4}, T = D e^{t'/8}; with r = e^{t'/8} this is R₀ = 2r², T = Dr. The proposal keeps R = 2r² but raises T to Dr³. That single change moves the level loss from T^{-1/3} = r^{-1/3} (the manuscript's dominant e^{-t'/24} term in η) to r^{-1}, matching the quotient term. This is the whole source of the simplification.

**E2. Opening at scale R (high stage).** The (R, δ_[m], ½)-round adds, by the proof of Lemma 2.10 with J = [m] fixed, at most m(10 log R/ℓ + 2m^{-1/10}) anchors. With R = 2r², r = 2^j: log R = (2j+1) log 2, so O(m(1+j)/ℓ + m^{9/10}) = O(m(1+j)/ℓ) for large m (m^{9/10} ≤ m/ℓ). Since the law is a point mass, "cheap with probability ≥ ½" means cheap, so the true row stays in the list {x ∈ K_i(S) : x R-cheap on W₀}. R ∈ [2, 2 log²(3m)] holds: r = 1 gives R = 2; r = b gives R = 2b² ≤ 2ℓ².

**E3. Output after a high stage, T = Dr³, R = 2r².** Fix labels, signs, zero positions (k_s log(2t+2)) and the catalogue values R π_{U₀} x_ℓ (k_s ν_m, Lemma 2.7; sign vectors have norm √m). The remaining members of Y_{k_s} differ by vectors of Λ(W₀ ∩ U₀^⊥), R-weakly stable (Lemma 2.3(c)); Lemma 2.2 with N = k_s u, h = m/(k_s u) ≥ 1 (a_s ≥ 1), A_* = 2, D = R gives
H_{k_s} ≤ (ν_m + log(2t+2))/u + c₁R^{-2}(a_s + log 3 − 1 + 2 log R).
With a_s < Dr³ and log R ≤ Cr³ the quotient term is ≤ C r³/(4r⁴) = O(1/r); the catalogue term is O(m^{-1/2} log⁴(3m)) ≤ C/ℓ ≤ C/r (r ≤ b ≤ ℓ). Levels: a_i ≥ T, a_{i+1} ≤ ¾a_i, so X = Σ C₂ a_i^{-1/3} ≤ C T^{-1/3} = C D^{-1/3}/r ≤ ½ for D large. Then 1+H₁ ≤ e^X(1+H_{k_s}) ≤ (1+2X)(1+H_{k_s}) gives H₁ ≤ 2H_{k_s} + 2X = O(1/r). Confirmed: **H₁ = O(1/r)**. Level anchors ≤ C₂ m Σ a_i^{-4}/ℓ ≤ C m T^{-4}/ℓ = O(m/(ℓ r^{12})).

**E4. Low stage at r, T = Dr, no opening.** With R = 1 the dense sums lie in a translate of a sublattice of ℤ^m (weakly stable). Lemma 2.2 with D = 1 gives H_{k_s} ≤ small + c₁(a_s + log 3 − 1 + …) = O(Dr) since a_s < Dr. (Equivalently, the ℓ¹ count (4em/w)^w used in (M4) gives H_{k_s} ≤ a_s + log 4 + small.) X ≤ C(Dr)^{-1/3} ≤ ½, so H₁ ≤ 2H_{k_s} + 2X = O(r). Anchors: C₂ m Σ a_i^{-4}/ℓ ≤ C m (Dr)^{-4}/ℓ = **O(m/(ℓ r⁴))**. Confirmed. When Dr > A₀ there are no levels: the stage is vacuous, adds no anchors, and its output is the full list with H₁ ≤ A₀ + log(t+1)/u ≤ O(r). The claimed O(r) holds in that case too, which matters because the frozen copy passed on is then the full list.

**E5. Accumulated anchor cost with the PREVIOUS stage's B** (B = u·H₁ of the preceding output, since log|C_i| ≤ u H₁).
- First stage (low, r = b): B = initial full list ≤ u log(em/u) + … ≤ u(ℓ/10 + 2) ≤ Cub. Charge O(m/(ℓb⁴))·Cub = O((mu/ℓ) 2^{-3J}).
- Low r = 2^j, j < J: previous output (scale 2r) gives B ≤ 2Cur; charge (m/(ℓr⁴))·2Cur = 2C(mu/ℓ)2^{-3j}. Sum O(mu/ℓ).
- **First high stage (r = 1, j = 0)**: preceding stage is low r = 2, B ≤ 2Cu (not O(u A₀)); anchors O(m/ℓ + m^{9/10}); charge O(mu/ℓ + m^{19/10}). This is the step that needs the low stages: without them the r = 1 opening would be charged at uA₀ and reproduce the location cost.
- High r = 2^j, j ≥ 1: B ≤ C u/(r/2) = 2Cu/r; charge O(m(1+j)/ℓ)·2Cu 2^{-j}. Sum ∝ Σ(1+j)2^{-j} = 4 exactly (= 1/(1−½)²). Telescoping check: (2j+4)2^{-j} − (2j+6)2^{-j-1} = 2^{-j}(j+1). Correct.
- **r = b (last high stage)**: anchors O(m(1+J)/ℓ) = O(m log ℓ/ℓ), B ≤ 4Cu/ℓ, charge O(mu log ℓ/ℓ²). Harmless.
- The m^{9/10} anchors per high stage times B_prev ≤ 2Cu over 2J+1 = O(ℓ) stages give O(m^{19/10} ℓ) ≤ m^{39/20}. (The plan absorbs m^{9/10} into m/ℓ; equivalent.)
- Remaining rows: m · B_last ≤ m · 2Cu/b = O(mu/ℓ).

Every stage's anchors are indexed into the preceding stage's terminal lists, exactly as in the manuscript's code ("index in its own list among the terminal lists of the preceding stage"); this is valid because lists only shrink under added anchor equations and the true row was in them.

**E6. Closing rounds.** In main.tex the last stage has t'_max ≤ 2B₀ = 2 log(eA₀), so η(t'_max) ≍ e^{-t'/24} ≍ A₀^{-1/24}: the remaining rows would cost mu·A₀^{-1/24} ≫ mu/ℓ. The closing rounds at R'_j = 4A₀2^j up to log²(3m) use full lists (opening only, no levels) to push the per-row cost down to ν_m + c₁(u/R'²)log(3mR'²/u) and finally to ν_m + O(u/ℓ³), with costs summing through the 4^{-j} decay. In the proposal, high stages with Dr³ > A₀ have no levels and are exactly such rounds (list = R-cheap members of K_i(S), counted by catalogue plus quotient), at scales R = 2r² up to 2b² ∈ (ℓ²/2, 2ℓ²]. At r = b, H₁ ≤ ν_m/u + O(ℓ/ℓ⁴), so the final rows cost O(mν_m + mu/ℓ³), the same final term as the manuscript. Inference: nothing the closing rounds provided is lost; they are absorbed into the r ≳ A₀^{1/3} part of the high stages. ("Removes the closing rounds" is accurate as a schedule statement. The work is not removed. It is renamed.)

**E7. Ranges.** Requires m^{9/10} ≤ u ≤ m (Prop 3.1 needs u ≥ m^{9/10}; the ball count needs k_s u ≤ m). For u < m^{9/10}: rows counted independently, log|A| ≤ t·u log(3em/u) ≤ m·m^{9/10}(ℓ/10 + 3) ≤ Cm^{39/20}, using monotonicity of u log(3em/u) on [0, m]. u = 0: at most one realization. Small m: t m log 2 ≤ m² absorbed into C. Set choices: (2J+1) stages × O(log ℓ) levels (the plan says O(ℓ), looser) rounds, m log 2 each: O(mℓ²) ≤ m^{39/20}.

**E8. Final bound.** C(mu/ℓ + m^{39/20}), identical to Theorem 4.1.

### COVERAGE
- Reconstructed: E1–E8 above from main.tex §§2–4.
- **Blindness breach, disclosed:** my first read of §5 printed lines 71–89 of L4-row-plan.md, which include the derivation paragraph and bullets below the table, not only the table. I had seen the plan's one-line justifications (e.g. "log(3mR²/w) = a_s + log 3 − 1 + 2 log R ≤ C r³", "B ≤ 2C u r") before deriving. The reconstruction above was done from the paper's lemmas, but it is not fully independent of that text.
- Not read for Stage 1: plan §§2–4, Lean files.
- Numeric checks: none needed for Stage 1; the arithmetic identities were checked by hand.

### DEPENDENCIES
Prop 3.1 (one_level, L3, unproved in Lean) with constants a₀, C₂; Lemma 2.7 (cheap catalogue, ν_m = O(m^{2/5} log⁴)); Lemma 2.4/2.2 (ball count, Blackthorn Prop 2.3); Lemma 2.3(c) (weak stability of the quotient); Lemma 2.10 proof with fixed J = [m].

### EXPOSURE
If Prop 3.1's loss were weaker than a^{-1/3} (say a^{-δ}, δ < 1/3), the high-stage choice T = Dr³ would give X = O(r^{-3δ}) and B_prev ≍ u r^{-3δ}; the high charge Σ(1+j)2^{-3δj} still converges for any δ > 0, so the schedule is robust to the exponent. The low charge needs the level anchor bound m a^{-4}/ℓ to decay faster than r^{-1}; any a^{-p}, p > 1 suffices. The schedule would break if the opening's anchor count were not O(m log R/ℓ), because then the j-weights would grow faster than (1+j).

## STAGE: PROOF-AUDIT

**VERDICT: VERIFIED** (conditional on the DEPENDENCIES below; no gap found in the derivation)

### CLAIM
L4-row-plan.md §§1–5: with low stages r = 2^j (j = J…1; T = Dr; no opening) followed by high stages r = 2^j (j = 0…J; opening R = 2r²; T = Dr³), b = 2^J ≤ ℓ < 2b, successive restrictions give log max(1,|A|) ≤ C(mu/log m + m^{39/20}) for all row problems with u ≤ m, with no closing rounds.

### EVIDENCE

**§3(a) Dense sums without an opening (R = 1 via the ℓ¹ count).** Integer y has |y_j| ≤ y_j², so ‖y‖₁ ≤ ‖y‖₂² ≤ w. The exact count #{x ∈ ℤ^m : ‖x‖₁ ≤ s} = Σ_j 2^j C(m,j) C(s,j) is ≤ (3em/s)^s for every 1 ≤ s ≤ m tested (all m < 200, and m ∈ {500, 1000, 2000}; worst ratio e^{-1}, at m = s = 1; script not published). So H_k ≤ a(k) + log 3 holds. With (4em/s)^s (the paper's (M4) constant) it would be a + log 4: same schedule. This route is needed, not cosmetic. In Lean, `LatticeFacts` has no ball-lemma field, and `quot_count` at R = 1 is useless because U₁(W) can be all of W (det ℤ^m = 1). The manuscript's t' < 1 case instead invokes Lemma 2.2 with D = 1 directly. The plan handles this correctly. The same count gives the first frozen cost u log(3em/u).

**§3(b) After an opening.** Per summand position the record is a sign (2) times either a zero marker or a label (≤ t) and a class of x modulo orth U (≤ e^ν by `cheap_classes`; sign vectors lie in `box m m` with normSq = m). The range is 2(1 + t e^ν) ≤ (2t+2)e^ν. In a fibre, z_ℓ − z'_ℓ = (x_ℓ − x'_ℓ)/2 (exact: entries of x − h are in {0, ±2}) lies in W (same G-row anchor equations, common v) and in orth U, so y − y' ∈ W ∩ orth U. `quot_count` with S = W, r² = w ∈ [1, m], normSq ≤ w bounds the classes modulo U; two fibre members in one class differ by an element of U ∩ orth U = 0 (ℚ is anisotropic for the dot product). Both fields use the same `L.U R W` with W = WS(v, S) after the opening. Choosing one representation per distinct y handles multiplicity. Result: H_k ≤ (log(2t+2)+ν)/u + c₁R^{-2} log(3mR²/w). Correct; this matches main.tex §4 "The densest sums" with Lemma 2.2 replaced by the `quot_count` field.

**§4 Reverse recursion.** Checked: a_i/2 ≤ a_{i+1} ≤ a_i/2 + log 2 ≤ 3a_i/4 (needs a_i ≥ 4 log 2; D ≥ 4); a drops by ≥ 2 − log 2 > 1 per step; 1 ≤ a_s < T including s = 0 (a₀ = log(em/u) ≥ 1 as u ≤ m); k_{i+1}u ≤ m; fuel ⌈1+log m⌉+1 suffices; Σ_{i<s} a_i^{-p} ≤ T^{-p}/(1−(3/4)^p); k_i c_i = k_{i+1} matches `one_level`'s c = ⌊exp(a/2)⌋₊ exactly. Enlarging C₂ is valid (H ≥ 0). From H ≤ (1+x)H' + x we get 1+H ≤ (1+x)(1+H'). ∏(1+x_i) ≤ 1/(1−X) ≤ 1+2X for X ≤ ½. Hence H₁ ≤ H_{k_s} + 2X + 2XH_{k_s} ≤ 2H_{k_s} + 2X. Chaining uses (S', C') as the next input; Hk is monotone in both C and S. Correct.

**§2 Stage invariant and uniformity.** `one_level`'s law depends on (P, k, S, aS, C). With aS = the zero-extended public v and common C, it is chosen once for the whole family. The plan states explicitly that μ is fixed before the restrictions. `round` and `outLists` depend on A; the plan restricts to a common S' (≤ 2^t ≤ 2^m choices: m log 2) and then to common new-anchor values. New anchors j ∈ S'∖S lie outside S_start, so every A ∈ F has A_j in the frozen list (F only shrinks), and the tuple range is ≤ exp(qB). After that, `outLists`/`WS`/`K` depend only on rows in S' (congruence lemma required; it is listed). Per round: log|F| ≤ log|F'| + m log 2 + qB. Summed: log|F_start| ≤ log|F_cur| + h m log 2 + |ΔS| B. Terminal: rows on S_final agree and the rest are in common lists of log size ≤ u H₁ = B_final, so log|F_final| ≤ t B_final ≤ m B_final. Opening: point mass on univ, ε = ½, E univ = ⊤ so the probability is 0 or 1, and an empty `roundBad` means every remaining true row is cheap. `anchors_fixed_law` gives 2m(10 log R/ℓ + 1/⌊m^{1/10}⌋) (meanCard = m). The charging is correct: opening and level anchors of a stage are both paid from the one frozen copy of the previous stage's terminal lists, as in the manuscript's code.

**§5 Schedule and telescoping.** All §5 lines agree with my Stage-1 reconstruction (E2–E7): log(3mR²/w) = a_s + log 3 − 1 + 2 log R; the quotient term is O(1/r); the catalogue term is O(m^{-1/2} log⁴) ≤ C/ℓ ≤ C/r; X ≤ CT^{-1/3} = O(1/r); the terminal rate at b is O(1/ℓ). The telescoping identity (2j+4)2^{-j} − (2j+6)2^{-j-1} = (j+1)2^{-j} holds, and the sum is 4. J depends only on m; D, C only on L and the `one_level` constants. No threshold reads row data. Numeric model of the charges (constants set to 1, D = 8, ℓ from 20 to 10⁶, A₀ ∈ {1, ℓ/10}): total anchor charge/(mu/ℓ) stays ≤ 93.2 and final-row cost/(mu/ℓ) ≤ 3, both flat in ℓ (script not published). This is a sanity check of the sums, not a proof.

**Comparison with main.tex §4.** Same theorem statement and same final bound C(mu/log m + m^{39/20}). Differences: (i) high-stage T is Dr³ rather than D e^{t'/8} = Dr, which removes the dominant e^{-t'/24} term of η; (ii) low stages run r up to b ≈ ℓ rather than √A₀ (stages with Dr > A₀ are vacuous); (iii) the closing rounds become the large-r high stages; (iv) the encoder (ordered labels, round lengths, indices) is replaced by subset and value restrictions. The intermediate statements (η(t'), the stage cost lines) differ from the manuscript's, so a Lean proof on this route formalizes Theorem 4.1's statement by a different proof of §4.

### COVERAGE
Read: main.tex §§1.4, 2, 3, 4 (lines 184–445); both Lean files in full; L4-row-plan.md in full. Not checked: the statement of `Entropy.log_card_l1_explicit` (not among the frozen inputs; its constant is checked only numerically above); the Lean proofs behind `anchors_fixed_law`, `fibres`, `rank_coord_ext`; the L4-plan.md and L4-handoff.md companions; the matrix reduction (§5 of main.tex). Stage-1 blindness breach disclosed above.

### DEPENDENCIES
`one_level` (Prop 3.1; `sorry` in Level-Statements.lean, the L3 target); `entropy_experiment` (`sorry`); the `LatticeFacts` fields `quot_count`, `cheap_classes`, `m0`, `Cnu`, `U_le`/potential fields (imported Blackthorn results as hypotheses); `anchors_fixed_law` (stated as proved via `Proofs.anchors_aux`, not replayed here); an ℓ¹ lattice-point lemma with constant 3 (or 4).

### ERRATA (none must-fix)
1. §5 bullet 2: "the preceding low scale 2 gives B ≤ C u". With the bullet-1 convention B ≤ C u r this is 2Cu. Constant only.
2. §5 bullet 3: "each stage has O(ℓ) rounds" is true but loose (1 + s = O(log ℓ)). Harmless.
3. §5: "O(m log R/ℓ + m^{9/10}) anchors, hence O(m(1+j)/ℓ)" silently uses m^{9/10} ≤ m/ℓ for large m. It should say so, or charge the m^{9/10} part separately: (2J+1)·m^{9/10}·O(u) = O(m^{19/10} ℓ) ≤ m^{39/20}.
4. §6 item 4 / fidelity: record in the Lean README (or a paper revision) that the formal route uses this schedule, not §4's, so "formalizes Theorem 4.1" is not read as "formalizes the §4 proof". The plan already flags this.
5. §3: "Hₖ ≤ a(k) + log 3" depends on the exact constant of `Entropy.log_card_l1_explicit`. Confirm it, or use log 4 throughout.

### Per-claim table

| ID | claim | outcome | evidence | must-fix? |
|---|---|---|---|---|
| S1.1 | Opening at R adds O(m log R/ℓ + m^{9/10}); high stage (T = Dr³, R = 2r²) outputs H₁ = O(1/r) | confirmed | E2, E3 | no |
| S1.2 | Low stage (T = Dr, no opening) outputs H₁ = O(r), adds O(m/(ℓr⁴)) | confirmed (also when vacuous) | E4 | no |
| S1.3 | Accumulated cost with previous B sums to O(mu/ℓ); first high stage and r = b fine | confirmed; first high stage is where the low stages pay off | E5 | no |
| S1.4 | Last high stage reaches H₁ = O(1/ℓ); closing rounds removed without loss | confirmed; closing rounds are absorbed into the large-r high stages, not eliminated as work | E6 | no |
| S1.5 | Ranges: m^{9/10} ≤ u ≤ m; u < m^{9/10} independent count; set choices O(mℓ²) | confirmed | E7 | no |
| S1.6 | Final bound equals Theorem 4.1 | confirmed | E8 | no |
| P3a | R = 1 dense bound via ℓ¹ count, H_k ≤ a + log 3 | confirmed (numeric for the constant 3) | §3(a) | no (erratum 5) |
| P3b | Post-opening bound via `cheap_classes` + `quot_count`, U ∩ orth U = 0 | confirmed | §3(b) | no |
| P4a | Reverse-order recursion, step facts, fuel, 1 ≤ a_s < T | confirmed | §4 | no |
| P4b | ∏(1+x_i) ≤ 1+2X; H₁ ≤ 2H_{k_s} + 2X | confirmed (needs X ≤ ½, ensured by D) | §4 | no |
| P2a | Stage invariant log|F_start| ≤ log|F_cur| + hm log 2 + |ΔS|B | confirmed | §2 | no |
| P2b | μ chosen before restriction; uniform over F | confirmed (law reads only common data: P, k, S, zero-extended v, C) | §2 | no |
| P2c | Restrictions charged correctly; new anchors lie in frozen lists | confirmed | §2 | no |
| P5a | Telescoping identity, Σ(1+j)2^{-j} = 4 | confirmed | §5 | no |
| P5b | Thresholds independent of row data | confirmed | §5 | no |
| P5c | Same final bound as Theorem 4.1 | confirmed (different intermediate route) | comparison | no (erratum 4) |
