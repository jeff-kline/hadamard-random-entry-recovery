# Fidelity review: L4+ external inputs (plan §2, §3, §5 D1)

Reviewer: cold fidelity pass (Opus), 19 Dec 2026. Read-only. Lean was not built.

**Sources.**
- Plan: a private planning note.
- Interface: `lean/LocalCount/Level/Defs.lean`, lines 93–116.
- Paper: `main.tex`, lines 205–292, at `9c336ac`.
- Blackthorn, checkout `6b090d5`, abbreviated **BC** = `bl-formalizations/hadamard-counting/`. Paths below are relative to `BC/HadamardCount/` unless they start with `vendor/`.

**Evidence produced here.** Both scripts were run locally.
- `d1check.py`: floating-point check of the D1 chain.
- `idcheck.py`: exact rational and integer check of the following, for random rational subspaces of Q^2, Q^3 and Q^4:
  - Stuhler's inequality with the saturated join;
  - H ≥ 1 and the integrality of H;
  - the quotient identity;
  - the dual identity (A(V) ∩ X is computed directly from its definition, not as a dual of the quotient).

  Four seeds, about 1,700 checks: 0 failures. There were 64 strict Stuhler cases and 31 cases with 0 < rank T < rank V and H(T) > 1. The largest height was H = 2975.

## Summary table

| input | true in model? | Blackthorn decl (file:line) | bridge steps | verdict | note |
|---|---|---|---|---|---|
| (i) the height laws: H ≥ 1, H(E_J)=1, H(V∩W)H(V+W) ≤ H(V)H(W) | Yes. The Gram matrix of an integral basis has positive integer determinant. Λ(E_J) has the standard basis. Stuhler's inequality holds for saturated L1, L2 ⊆ Z^m, and the saturated join only lowers the left side. Verified exactly. | `uncrossing_log_det_rank`, Counting/SingleScale/LargestMinimizer.lean:291. `one_le_det_of_le_ZVec`, same file :109. `det_bot`, vendor/annals_reverse_minkowski/Submission/Filtration.lean:52 | H1–H4 below | FAITHFUL | §7 cites `potential_submodular` (:344). That theorem is the R-shifted corollary. The direct source is `uncrossing_log_det_rank` with L = ZVec m. |
| (ii) the quotient identity Vol(Q(T,V), V∩T^⊥, d(V)−d(T)) | Yes. Λ(T) = Λ(V) ∩ T is primitive in Λ(V), so covol(q_TΛ(V)) = covol Λ(V) / covol Λ(T). Edge cases: T=V gives X=0 and t=0. T=0 gives X=V and t=d(V), using H(⊥)=1. Verified exactly. | General: `det_intermediate_mul`, vendor/.../Submission/Filtration.lean:1089, with M' = `quotLattice ℒ S`. Specific: `scaledQuot_stable` :797 | V1–V5 | FAITHFUL | The sign agrees with Blackthorn: det Q = det ℒ / det ℒ'. §7 says the cited results "do not directly implement the general identities". A general real-lattice version does exist (left). |
| (iii) the dual identity Vol(A(V), V∩T^⊥, d(T)−d(V)) | Yes. For z ⊥ T, ⟨z,b⟩ = ⟨z, q_T b⟩. So A(V) ∩ X is the dual of Q(T,V) in X, with covolume covol Λ(T) / covol Λ(V). Edge cases: T=0 gives t=−d(V). T=V gives t=0. Verified exactly. | General: `dual_coarea_det_orth`, DualInSpan.lean:801 (det N = det M / det ℒ). `det_dualInSpan` :241. `mem_dualInSpan_iff` :60. Specific: `dual_drop_det`, LargestMinimizer.lean:950, det Mx = exp(P(U₁)−P(U)) | V1–V6 | FAITHFUL | Unscaling `dual_drop_det` by R^{rank U − rank U₁} gives exp(d(U₁)−d(U)). This matches the plan's sign. |
| (iv) the ball estimate | Yes. It is Prop. 2.3 / (2.1) with A=2, x=c=0 and r=2√N. The rank is dim B ≤ m ≤ hN. Edge cases: empty P and m=0 both give LHS 0 ≤ RHS, because 3hD² ≥ 3. | `LogCardBallLe`, Statements/LatticePoints.lean:303. Proved by `log_card_ball_le`, LatticePoints/BinomialBound.lean:77. `weaklyStableGram_iff_covolumeLowerBound`, LatticePoints/Gaussian/GramCovolume.lean:83. `ambientTranslateBall_projection`, LatticePoints/TranslateBall.lean:215 (finiteness) | B1–B8 | FAITHFUL | The rate is N/D². `LogCardBallLeRate` (:316) gives N/D and would not produce `quot_count`'s r²/R² (see §3). `Level.c1` = `ballCountConstant 2`. |
| (v) the catalogue estimate with dualBound | Yes. M = R(G∩X) is a sublattice of A = RG of rank dim X < k, with det = R^{dim X}e^t ≤ e^w. Rz lies in M with ‖Rz‖ ≤ R√m. Edge cases: X=0 forces z=0, and then needs w ≥ 0 and k ≥ 1; Blackthorn treats rank 0 explicitly. Empty P gives 0 ≤ dualBound. | `small_sublattice_vectors_ncard_le_of_short_vectors`, Counting/SingleScale/StableBallCount.lean:330. `shortSublatticeVectors` :314. `exists_catalogue_span_vectors`, Counting/Multiscale/MultiscaleStages.lean:43. `dualBound`, Counting/Multiscale/MultiscalePrefixes.lean:568. `det_closure_le_det`, vendor/.../Filtration.lean:730 | C1–C6 | FAITHFUL | The plan's formula matches `dualBound` symbol for symbol: σ = 10(log n + 2), 33e^w√k₀, (3/2)exp(πσ²s²), ⌈R√n⌉+1, and the ℕ-cast (4N+2). Its proof is `dual_catalogue_finite_and_bound` (:604) with any stable A. |
| D1: m0 = 3, Cnu = 10^7 | Yes. Coefficient total 3 + 21 + 3,920,400 = 3,920,424 ≤ 10^7. | `dualBound` :568 | none (numerical) | FAITHFUL | Largest sampled ratio log dualBound / (m^{2/5}ℓ^4) = 113,133.36. This reproduces the plan's figure. |

## 1. The exact Lean statements relied on

Statements/LatticePoints.lean:303–311:
```lean
def LogCardBallLe : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} (V : Submodule ℝ E) (b : Basis (Fin k) ℝ V) (x c : E)
    (A N D h r : ℝ), 0 ≤ N → 1 ≤ D → 1 ≤ h →
    CovolumeLowerBound (Submodule.span ℤ (Set.range b)) D →
    (k:ℝ) ≤ h*N → r ≤ A*Real.sqrt N →
    Real.log (max 1
      ((ambientTranslateBall V (Submodule.span ℤ (Set.range b)) x c r).ncard : ℝ)) ≤
      ballCountConstant A * (N / D^2) * Real.log (3*h*D^2)
```
`LogCardBallLeRate` (:316) has the same hypotheses but `(N / D)`. `CovolumeLowerBound L D` (:102) requires D^k ≤ subspaceCovolume V' b′ for every basis b′ of every subspace V′ made of vectors of L. Here L lives in E := ↥V, because `range b ⊆ V`.

StableBallCount.lean:314 and :330:
```lean
def shortSublatticeVectors (A) [DiscreteTopology A] (k : ℕ) (w r : ℝ) :=
  {f ∈ A | ‖f‖ ≤ r ∧ ∃ M (hM : M ≤ A), f ∈ M ∧ finrank ℤ M < k ∧ determinant M ≤ exp w}
theorem small_sublattice_vectors_ncard_le_of_short_vectors (A) [DiscreteTopology A]
    (hrank : finrank ℤ A ≤ n)
    (hstab : ∀ A' (_ : A' ≤ A) [DiscreteTopology A'], determinant A' ≥ 1)
    (hshort : ∀ M [DiscreteTopology M], M ≤ A → 0 < finrank ℤ M → finrank ℤ M < b₀ →
       determinant M ≤ exp w → ∃ u, (∀ j, u j ∈ M) ∧ LinearIndependent ℝ u ∧ ∀ j, ‖u j‖ ≤ L) :
    ℱ.Finite ∧ ℱ.ncard ≤ b₀ * C_ball^b₀ * ((4*N_row+2 : ℕ) : ℝ)^b₀
    -- σ = 10(log n + 2), C_ball = (3/2) exp(π σ² L²), N_row = ⌈R_row⌉₊ + 1
```
In the excerpt above, implicit binders and the `EuclideanSpace` type are abbreviated. The full text is at the cited lines. `exists_catalogue_span_vectors` (MultiscaleStages.lean:43) supplies `hshort` with L = 33·exp w·√k₀, using only `hstab`. `determinant` is √det(BᵀB) for `finBasis` (vendor/annals_reverse_minkowski/ChallengeDeps.lean:46). Its logarithm is therefore the plan's t, not 2t.

LargestMinimizer.lean:291:
```lean
theorem uncrossing_log_det_rank (L) [DiscreteTopology L] {M₁ M₂} [..] (h₁ : M₁ ≤ L) (h₂ : M₂ ≤ L)
    (hp₁ : Primitive M₁ L) (hp₂ : Primitive M₂ L) :
    let I := M₁ ⊓ M₂; let S := primitiveClosure L (M₁ ⊔ M₂)
    log (determinant S) + log (determinant I) ≤ log (determinant M₁) + log (determinant M₂) ∧ ...
```

vendor/.../Filtration.lean:1089 (`det_intermediate_mul`): for ℒ′ primitive in ℒ with S = realSpan ℒ′ and M′ ≤ quotLattice ℒ S, `det (interLattice ℒ S M') = det ℒ' * det M'`. With M′ = quotLattice ℒ S, the pullback is ℒ.

DualInSpan.lean:801 (`dual_coarea_det_orth`): for M primitive in ℒ and N = dualInSpan ℒ ⊓ (realSpan M)ᗮ, `finrank N + finrank M = finrank ℒ ∧ determinant N = determinant M / determinant ℒ`.

## 2. Bridges from Blackthorn's types to the plan's rational formulation

ι denotes the map ℚ^m → `EuclideanSpace ℝ (Fin m)` given by x ↦ `WithLp.toLp 2 (fun j => (x j : ℝ))`. It is isometric: ⟪ιx, ιy⟫ = ↑(dotLin x y). Bridges marked **[N]** are nontrivial.

**Shared bridges.**
- S1 **[N]**: ℚ-linear independence of rational vectors implies ℝ-linear independence after ι. This is rank invariance under field extension.
- S2 **[N]**: for a rational subspace V, ι(Λ(V)) = ZVec m ∩ span_ℝ(ιV). That is, Z^m meets the real extension only in integer points of V. Hence ιΛ(V) is `Primitive` in ZVec m, and `realSpan` ιΛ(V) = span_ℝ ιV.
- S3 **[N]**: `determinant` (via `finBasis`) of ι(span_ℤ b) equals √(Gram det b) for every rational ℤ-basis b. This needs basis independence of the Gram determinant under unimodular change, plus `DiscreteTopology` for the ℤ-span of an ℝ-independent family.
- S4: rational orthogonal projection commutes with ι: ι(q_T x) = (span_ℝ ιT)ᗮ.starProjection (ιx). This uses uniqueness of the orthogonal decomposition (package B).

**(i) Height laws.**
- H1: apply `uncrossing_log_det_rank` with L = ZVec m and M_i = ιΛ(V_i). Primitivity comes from S2.
- H2: ιΛ(V) ⊓ ιΛ(W) = ιΛ(V∩W). This is easy.
- H3 **[N]**: `primitiveClosure` (ZVec m) (ιΛ(V) ⊔ ιΛ(W)) = ιΛ(V+W). Use realSpan(M₁ ⊔ M₂) = span_ℝ ι(V+W) together with S2.
- H4: S3 gives determinant² = H. Exponentiate, square, and cast to ℕ. H(E_J) = 1 and H ≥ 1 are elementary and need no Blackthorn declaration (or use `one_le_det_of_le_ZVec`).

**(ii)–(iii) Volume identities.**
- V1: ℒ = ιΛ(V) and ℒ′ = ιΛ(T) are discrete, and ℒ′ is primitive in ℒ (S2 and Λ(T) = Λ(V) ∩ T).
- V2: `quotLattice` ℒ (realSpan ℒ′) = ι Q(T,V), by S4.
- V3 **[N]**: rational-basis extraction. Vol requires a **rational** ℤ-basis spanning X over ℚ. Blackthorn's `finBasis` is real, so the adapter must show that the lattice is ι of a rational lattice and take a rational basis. Then S3 transfers the determinant.
- V4: rank: finrank quot = dim V − dim T (`finrank_eq_add_finrank_quotLattice`, Filtration.lean:908).
- V5: logarithms: ½ log H(V) − ½ log H(T) = log det ℒ − log det ℒ′.
- V6 **[N]**: dualInSpan(ιΛ(V)) ⊓ (span_ℝ ιT)ᗮ = ι(A(V) ∩ X). Use `mem_dualInSpan_iff`. A real vector of span_ℝ ιV with integral pairings against Λ(V) is a rational combination of the dual basis, so it lies in ι(ℚ^m).

  The alternative is to prove (ii) and (iii) directly over ℚ by the extend-a-basis argument in plan §3. This avoids V3 and V6 and is probably cheaper.

**(iv) Ball estimate.**
- B1: G is a ℤ-submodule with rational basis g, from Vol(G,B,t₀).
- B2: V := span_ℝ ιg, and b : Basis (Fin k) ℝ V, by S1.
- B3: ι''G is the coercion of span_ℤ (range b).
- B4 **[N]**: prove `CovolumeLowerBound` in E := ↥V through `weaklyStableGram_iff_covolumeLowerBound`. Take a family u in G of positive Gram determinant. It is ℚ-independent; let X′ be its ℚ-span. Lower gives Vol(G,X′,t) with t ≥ j·log D. Write u = M·c with M an integer matrix and det M ≠ 0. Then det Gram u = (det M)²e^{2t} ≥ D^{2j}. (`det_le_of_submodule_same_rank`, vendor Filtration.lean:456, is the real-lattice form.)
- B5: squared norm ≤ 4N gives ‖ιz‖ ≤ 2√N = A√N with A = 2.
- B6: finiteness of the ball set (`ambientTranslateBall_projection`, :215). Without it, `ncard` is 0 and monotonicity fails. Also |P| = ncard(ι''P), because ι is injective.
- B7: `Level.c1` = `ballCountConstant 2`, by ring arithmetic.
- B8: k = dim B ≤ m ≤ hN.

**(v) Catalogue estimate.**
- C1: A := `smulLattice` R (ι''G), with `DiscreteTopology` from S3 and `discrete_smulLattice_inst`.
- C2: hrank by `lattice_rank_le` (LargestMinimizer.lean:211).
- C3 **[N]**: hstab for **every** sublattice A′ ≤ A, not only saturated slices. Let X′ be the ℚ-span of R⁻¹A′. `det_closure_le_det` gives det(A ⊓ span A′) ≤ det A′, and A ⊓ span A′ = Rι(G∩X′). Then `det_smulLattice_pos` and S3 give det = R^{dim X′}e^t ≥ 1 from Lower(−log R). A′ = ⊥ is handled by `det_bot`.
- C4: the witness lattice M = Rι(G∩X). Its rank is dim X < k (S1). Its determinant is R^{dim X}e^t ≤ e^w.
- C5: ‖Rιz‖ ≤ R√m.
- C6: injectivity of scaling. The N_row of `small_sublattice_vectors…` (⌈R_row⌉₊+1 with R_row = R√m) is syntactically `dualBound`'s `Nat.ceil (R * Real.sqrt n) + 1`, with n = m. `dual_catalogue_finite_and_bound` (:604–616) is exactly this assembly for one specific A.

## 3. Signs and scaling

- **log vs log².** Vol fixes Gram = exp(2t), so t is a log covolume. d = ½ log H is the same quantity. Blackthorn's `determinant` is √Gram and `potential` uses log `determinant`. Lower(a = log D) ⇔ covol(G∩X) ≥ D^{dim X} ⇔ `WeaklyStableGram` D (D^{2k} ≤ Gram). All consistent.
- **R vs R².** In C, the ball input with D = R and N = r² gives c₁(r²/R²)log(3·(m/r²)·R²). This is exactly `quot_count`'s `c1 * (r^2/R^2) * log(3*m*R^2/r^2)`. With `LogCardBallLeRate` the factor would be r²/R, which exceeds the field's bound whenever R > 1. **Confirmed: N/D is insufficient and N/D² is needed and available.**
- **√m vs m.** The catalogue's squared norms ≤ m give radius R√m, which is `dualBound`'s ⌈R√n⌉. The ball's squared norms ≤ 4N give r = 2√N with A = 2, which is the A_* = 2 of paper Lemma 2.4.
- **Dual sign.** The second identity gives t = d(T) − d(V) ≤ 0 possible. Lower uses a = −log R, so R(G∩X) has log det t + dim X·log R ≥ 0. This is the stability `hstab` needs. It matches `dualScaled_stable` / `dual_drop_det`.

## 4. Joint satisfiability (key check)

**Model.**
- H(V) = Gram det of any ℤ-basis of Λ(V). It is well defined (unimodular invariance) and lies in ℕ_{≥1}.
- d = ½ log H.
- The metric is the standard dot product on ℚ^m, extended to ℝ^m by ι.
- Q and A are as in plan §3.

**Each input holds in this one model.**
1. Package A laws: Stuhler for saturated lattices (proof sketch: project along span(L1∩L2); orthogonal projection does not increase covolume). Exact checks: 0 failures.
2. Both identities hold for **all** rational T ≤ V, with the **same** H. Exact checks: 0 failures.
3. The ball and catalogue inputs do not mention H. They are universally quantified statements over (m, B, G, P). Lower forces G to be a full ℤ-lattice in B, so they are instances of the Blackthorn theorems above.

**Lower is satisfiable as stated.**
- It quantifies over **all** rational X ≤ B and demands that G∩X be a full lattice in X.
- This holds because G is the ℤ-span of a ℚ-basis of B consisting of rational vectors. Every rational x ∈ X has an integer multiple in G, so G∩X spans X over ℚ, and it is a free subgroup of rank dim X.
- This would fail for real subspaces. It does not fail for rational ones, so no vacuity arises. (C and D2 build G as q_UΛ(S) and A(U), both rational.)

**Vacuity probes.**
- H ≡ 1 satisfies Package A, as the plan notes. However, the first identity at T = 0 reads Vol(Λ(V), V, d(V)). This forces H(V) = Gram(Λ(V)). So the full input package pins H to the true height: no spurious model exists, and the true model satisfies everything.
- The empty basis has determinant 1, so the X = 0 case is uniform.
- Weak and strict inequalities:
  - Lower: t ≥ dim X·a (weak).
  - Witness: t + dim X·log R ≤ w (weak). It is obtained from CheapWith's strict <.
  - Rank: dim X < k (strict). This matches `finrank ℤ M < k₀` and CheapWith's strict rank bound.
  - None is over-strict.
- Hypothesis ranges. Ball: N > 0, h, D ≥ 1 ⊆ Blackthorn's 0 ≤ N, 1 ≤ D, 1 ≤ h. Catalogue: m ≥ 3, R > 1, k ≥ 1, w ≥ 0 are stronger than Blackthorn needs (it needs none of them), so they do no harm. The uses in C and D2 meet them:
  - C: r² ∈ [1, m] ⇒ N > 0 and h = m/N ≥ 1. R ≥ 1 ⇒ D ≥ 1.
  - D2: R ≥ 2 > 1. k = ⌊m^{1/10}⌋ ≥ 1. w = (log m)/10 ≥ 0.
- The C and D2 derivations were re-checked:
  - C: G∩X = Q(U, U+X) for X ≤ S∩U^⊥, and (U+X)∩U^⊥ = X. |{q_U(y−y₀)}| = classesMod F U, because ker q_U = U ≤ S. Squared norm ≤ 4r² holds before projection.
  - D2: T = U∩X^⊥ gives U∩T^⊥ = X. p_Ux ∈ A(U) ∩ (U∩T^⊥) with T = U_R(W∩x^⊥) ≤ U. The log volume is t + dim X·log R = Φ(W∩x^⊥) − Φ(W). For x = 0: T = U, X = 0, z = 0.

  No step is missing.

## 5. D1 arithmetic

- ℓ = log 3m ≥ 1, and σ = 10(log m + 2) ≤ 30ℓ ⇔ 2 ≤ 2 log m + 3 log 3, which holds.
- N_b ≤ R√m + 2 ≤ 2ℓ²√m + 2 ≤ 4ℓ²m, so 4N_b + 2 ≤ 18ℓ²m.
- log(4N_b+2) ≤ log 18 + 2 log ℓ + log m ≤ 3 + 3ℓ ≤ 6ℓ. The plan's looser 21ℓ is also valid.
- log dualBound = log k + k·log(3/2) + kπσ²s² + k·log(4N_b+2) ≤ 3k + 21kℓ + 4·900·1089·ℓ²k²e^{2w}.
- k² e^{2w} ≤ m^{1/5}·m^{1/5}. Then 3k, 21kℓ ≤ (·)m^{2/5}ℓ⁴ and ℓ² ≤ ℓ⁴, so the total is ≤ 3,920,424·m^{2/5}ℓ⁴ ≤ 10^7·m^{2/5}ℓ⁴.
- The numerical check covered 5,282 values of m (3..4999, log-spaced to 10^12, and j^10 ± 1), at R = 2 and R = 2ℓ². Every intermediate inequality held, and the chain bound held. The largest ratio was 113,133.36.
- dualBound > 0 for k ≥ 1, so taking exp∘log is valid. m0 = 3 works (any m0 ≥ 1 would). Cnu = 10^7 has a margin of about 2.5×.

## 6. Required fixes

No fix is required for mathematical truth, faithfulness, or satisfiability. The source map needs these corrections before C and D2 adapters are written:

1. **§7, height law:** cite `uncrossing_log_det_rank` (LargestMinimizer.lean:291) with L = ZVec m as the direct source of the H inequality. `potential_submodular` (:344) is its R-shifted corollary.
2. **§7, volume identities:** the sentence "they do not directly implement the general rational identities" is accurate for `scaledQuot_stable`, `dualScaled_stable` and `dual_drop_det`, but general real-lattice identities do exist. They are `det_intermediate_mul` (vendor/annals_reverse_minkowski/Submission/Filtration.lean:1089; take M′ = quotLattice) and `dual_coarea_det_orth` (DualInSpan.lean:801). Add them. Still prefer a direct ℚ proof to avoid bridges V3 and V6.
3. **§3 ball / §7:** record bridges B4 (`weaklyStableGram_iff_covolumeLowerBound`, GramCovolume.lean:83, plus the integer-matrix index argument) and B6 (finiteness via `ambientTranslateBall_projection`, TranslateBall.lean:215). Note that `CovolumeLowerBound` is instantiated at E := ↥V.
4. **§3 catalogue / §7:** record bridge C3. Stability of **all** sublattices of RG follows from the saturated slices via `det_closure_le_det` (vendor Filtration.lean:730). This is the "future adapter" implication the plan already flags. Name the declaration.

VERDICT: CLEAR-FOR-C-D2
