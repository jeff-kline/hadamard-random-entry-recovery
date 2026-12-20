# `LatticeFacts` field map (L0b, 18 Dec 2026)

`LocalCount.Level.LatticeFacts` (lean/LocalCount/Level/Defs.lean, branch `lean-l0b`) states the Section 2
inputs as hypotheses. For each field the table gives:
- the paper item;
- the matching declaration in Blackthorn's Lean package (paths under `hadamard-counting/HadamardCount/`,
  from the static probe, audit/lean-probe.md);
- the bridge needed to discharge the field from that declaration.

None of the bridges has been built yet. The paper's own deductions are NOT fields; they are pinned theorems
in `Level/Statements.lean`, to be proved from the fields:
- Lemma 2.5 (fibres; it uses no field);
- Lemma 2.9 (rank under coordinate extension);
- Lemma 2.10 (anchors under a fixed law);
- Lemma 3.2 (entropy experiment);
- Lemma 3.3 (the law);
- Proposition 3.1 (one level).

Conventions: vectors live in ℚ^m, so every subspace is rational. "Projection onto X" is replaced by
"class modulo orth X"; the two agree because the dot product on ℚ^m is anisotropic. Blackthorn works with
`Submodule ℤ (EuclideanSpace ℝ (Fin n))`. The bridge W ↦ Λ(W) = W ∩ ℤ^m, transported to real
coordinates, is shared by every row of the table below.

| Field | Paper item | Blackthorn declaration | Bridge to build | Note |
|---|---|---|---|---|
| `ldet`, `ldet_bot`, `ldet_nonneg` | log det Λ(V); det Λ(0)=1; det Λ(V) ≥ 1 | `potential R L'` (log det − rank·log R), Counting/SingleScale/LargestMinimizer.lean | define ldet V := log det Λ(V); integrality of a basis gives ≥ 1 | Paper §3 opening (Bl l. 432) |
| `Phi`, `U`, `Phi_le`, `U_le`, `pot_U`, `U_largest` | Lemma 2.3(a): minimum and largest minimizer | `exists_largestMinimizer`, `largestMinimizer`, `largestMinimizer_le/_min/_max_finrank`, `minPotential` | translate `largestMinimizer R (Λ W)` back to a subspace; Lean's version uses `Classical.choose` with fallback ⊥ | lower bound −dim U·log R is DERIVED (from `ldet_nonneg` + `pot_U`), not a field; Blackthorn states −n log R |
| `U_mono` | Lemma 2.3(b): nesting | `largestMinimizer_le_of_primitive` | primitivity of Λ(W') in Λ(W) for W' ≤ W (saturation) | monotonicity of Φ is DERIVED from `Phi_le` + `pot_U` |
| (none) | Lemma 2.3(c): quotient R-weakly stable | `scaledQuot_stable` | used only inside `quot_count` | |
| `quot_count` | Lemma 2.4 (quotient count), c₁ = 1+4(8πe+12) | `LogCardBallLe` (Prop 2.3/(2.1)) with `scaledQuot_stable`, `scaledStable_translate_ball_log` | the paper's proof of Lemma 2.4: N = r², h = m/r², D = R, A* = 2; classes mod U ↔ projections to S∩U^⊥ | paper's own deduction from two imported facts; kept as a field for now and could become a theorem later |
| `m0`, `Cnu`, `cheap_classes` | Lemma 2.7 (cheap projections), ν_m = C_ν m^{2/5} log⁴(3m) | `scaledProjection_mem_catalogue`, `dual_catalogue_finite_and_bound` (`dualBound n k₀ w R`), `translate_catalogue_finite_and_bound` | packaging: k₀ = ⌊m^{1/10}⌋, w = (1/10) log m, bound `dualBound` by exp ν_m for R ≤ 2log²(3m), m ≥ m₀; classes mod orth U ↔ R·π_U x | the "Step 3 extension to W ∩ E_J" is free because his lemmas take any L ≤ ℤⁿ |
| `ldet_coord` | step in the proof of Lemma 2.9: det Λ(V ∩ E_J) ≤ det Λ(V) | quotient coarea `determinant_quot_generic` (vendor/.../Submission/SubLattice.lean) | coarea + contraction by the coordinate projection + integrality of p Λ(V) | **Disclosure:** this field is the main lattice step of the paper's Lemma 2.9. In Lean, Lemma 2.9 is proved from it plus potential facts, so "Lemma 2.9 formalized" must say "modulo `ldet_coord`" until the bridge is built |

## Checks still to do (non-vacuity)
- Build one instance of `LatticeFacts` from Blackthorn's package; that is the L4 bridge work. Until then,
  the fields are only checked for satisfiability by hand. All are true statements about ℤ^m lattices: each
  either is a theorem of [Bl] for arbitrary saturated L ≤ ℤⁿ or follows from one by the stated bridge.
- No field quantifies over a realization or over anchors, so the law μ of Proposition 3.1 cannot depend on
  hidden rows through the interface.
- Quantifier order in `one_level`: ∀ data (P, k, S, a_S, 𝒞) ∃ μ ∀ realizations A extending a_S. Statement
  checked by the coordinator; a cold fidelity audit of the L0b statements is still to run.
