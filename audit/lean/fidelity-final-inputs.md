# Fidelity review of the five lattice inputs (`AllInputs`), branch `l4` at d0827a4

Reviewer: independent cold reviewer (Opus). Written 2026-12-19. Read-only review; Lean not built.
The earlier review (`fidelity-L4plus-inputs.md`) and `plan-inputs-instance.md` were not opened before the
verdict block below was written.

Status: COMPLETE. Verdict block written before the earlier review was opened; appendix written after.

## Files read

- `lean/LocalCount/Level/Defs.lean` (`Vec`, `Sub`, `IVec`, `toVec`, `dotLin`, `orth`, `E`, `dim`, `c1`, `pot`)
- `lean/LocalCount/L4Plus/{Height, Inputs, DualInputs, DualBound, Assemble}.lean`
- `lean/LocalCount/L4Plus/ProjOrth.lean` (`dot`, `projU`, `coprojU`, `mem_orth`, `sup_inf_orth`, `dim_split`)
- Paper `main.tex` section 2 (Definition 2.1 and Lemmas 2.1 to 2.9)
- Blackthorn 6b090d5: `Statements/LatticePoints.lean`, `LatticePoints/BinomialBound.lean`,
  `Counting/SingleScale/StableBallCount.lean`, `Counting/Multiscale/{MultiscaleStages, MultiscalePrefixes}.lean`,
  `Counting/SingleScale/LargestMinimizer.lean`, `vendor/annals_reverse_minkowski/ChallengeDeps.lean`

## Notation used below

- `ι : ℚ^m → ℝ^m` is the coordinatewise cast into `EuclideanSpace ℝ (Fin m)`. It is injective and
  ℚ-linear, and `⟪ι u, ι v⟫ = ((dot u v : ℚ) : ℝ)`.
- `Λ(V) = V ∩ ℤ^m`. Both `Lam` (package C: `y ∈ V ∧ ∃ z : IVec m, toVec z = y`) and `D2.Lam`
  (`v ∈ V ∧ ∀ i, ∃ n : ℤ, v i = n`) are this set (`D2_Lam_eq` in `Assemble.lean`).
- `orth U = ⨅_{u ∈ U} ker ⟨u,·⟩`, which is exact dot-product orthogonality (`mem_orth`). `E J` is
  `{x : x_i = 0 for all i ∉ J}`. `dim = finrank ℚ`. `coprojU T = id − projU T`, where `projU T` is
  the exact rational orthogonal projection onto `T` (ProjOrth.lean). So `coprojU ⊥ = id` and
  `orth ⊥ = ⊤`.
- `Vol G X t`: there is `b : Fin (dim X) → ℚ^m`, ℚ-linearly independent, with ℚ-span `X`,
  whose ℤ-span equals the set `G ∩ X`, and with `((det [dot (b i) (b j)] : ℚ) : ℝ) = exp(2t)`.
  Because a ℤ-basis of a lattice is unique up to a unimodular change, `t` is then unique:
  `t = log covol(G ∩ X)`. `Vol G ⊥ t` holds exactly when `0 ∈ G` and `t = 0`, because the empty
  basis has ℤ-span `{0}` and Gram determinant 1.
- `Lower G B a`: `G ⊆ B`, and every rational `X ≤ B` has some `t` with `Vol G X t` and `dim X · a ≤ t`.
  Taking `X = B` shows that `G` is the ℤ-span of a rational basis of `B`, so `G` is a full-rank
  lattice in `B` with rational coordinates. For such a `G`, every rational `X ≤ B` meets `G` in a
  full-rank lattice of `X` with a rational ℤ-basis, so the `Vol` part is automatic. The real content
  is then: every rank-`j` sublattice of `G` has `log covol ≥ j·a`, that is, `G` is
  `e^a`-weakly stable in the sense of Blackthorn's Definition 2.1. A full-rank sublattice of `G ∩ X`
  has covolume at least that of `G ∩ X`, so a bound on the `G ∩ X` gives a bound on all sublattices.

## (i) `HeightData` (Height.lean)

**Lean.** `H : ∀ {m}, Sub m → ℕ` with, for every `m`, every rational `V, W ≤ ℚ^m` and every
`J ⊆ Fin m`: (a) `1 ≤ H V`; (b) `H (E J) = 1`; (c) `H (V ⊓ W) * H (V ⊔ W) ≤ H V * H W` in ℕ.
`ld V = log((H V : ℝ))/2`. There are no other fields.

**Model.** `H V = det Gram(any ℤ-basis of Λ(V))`, with `H ⊥ = 1` (empty Gram determinant).
- (a) The Gram matrix of integer vectors is an integer positive-definite matrix, so its determinant is
  a positive integer. This holds for every `m`, including `m = 0`.
- (b) `Λ(E J)` has ℤ-basis `{e_j : j ∈ J}`, whose Gram matrix is the identity. `J = ∅` gives `⊥`, and
  `J = univ` gives `ℤ^m`.
- (c) This is the square of Stuhler's inequality `det Λ(V∩W)·det Λ(V+W) ≤ det Λ(V)·det Λ(W)`.
  Sketch: `Λ(V) ∩ Λ(W) = Λ(V∩W)` is primitive in both. `Λ(V)+Λ(W) ⊆ Λ(V+W)` have the same rank, so
  `det Λ(V+W) ≤ det(Λ(V)+Λ(W))`. Let π kill `V∩W`. Then `det(Λ(V)+Λ(W)) = det Λ(V∩W)·det(πΛ(V)+πΛ(W))`,
  and since `πV ∩ πW = 0`, `det(πΛ(V)+πΛ(W)) ≤ det πΛ(V)·det πΛ(W)`. Finally
  `det Λ(V) = det Λ(V∩W)·det πΛ(V)`, and likewise for W.
  Lean source: Blackthorn 6b090d5 `vendor/annals_reverse_minkowski/Submission/Uncrossing.lean:489`
  `uncrossing_det`, for primitive `L₁, L₂ ≤ L` with `L = ℤ^m`. It needs one more step, the
  full-rank inclusion `Λ(V)⊔Λ(W) ≤ Λ(V+W)`.
- Edge cases: `V ≤ W` makes (c) an equality. `m = 0` makes every value 1. The cast ℕ → ℝ in `ld`
  is harmless, because `1 ≤ H` keeps the log finite and `ld ≥ 0`.

**Exact check** (`fid_inputs_check.py`, seeds 1 to 3, m ∈ {2,3,4}): 750 random pairs passed (a), (b)
and (c). An independent cross-check (`fid_minors_check.py`) computed `H` by the Plücker formula
`Σ minors² / gcd(minors)²` and agreed in 400 cases. It also tested 187 pairs in ℚ^4 with V and W
incomparable and `V∩W ≠ 0`: (c) held in all 187, strictly in 185.

**Verdict: FAITHFUL** (true in the model).

## (ii) `QuotVol` (Inputs.lean)

**Lean.** For every `m` and rational `T ≤ V`:
`Vol (coprojU T '' Λ(V)) (V ⊓ orth T) (ld V − ld T)`. So the set `Q(T,V) = q_T Λ(V)`, intersected
with `X = V ∩ T^⊥`, must be the ℤ-span of a rational ℚ-basis of `X` (with exactly `dim X` vectors)
whose Gram determinant, cast to ℝ, equals `exp(log H V − log H T) = H V / H T`.

**Model proof.** `Q ⊆ X`, because `q_T x ∈ orth T` and `q_T x = x − p_T x ∈ V`. So `Q ∩ X = Q`.
`Λ(T) = Λ(V) ∩ T` is primitive in `Λ(V)`, so a ℤ-basis `a` of `Λ(T)` extends to a ℤ-basis `(a, c)`
of `Λ(V)`. Since `q_T` is ℚ-linear and kills `Λ(T)`, `Q = ℤ-span(q_T c)`. The vectors `q_T c` are
rational (`projU` is ℚ-linear over ℚ^m) and ℚ-independent modulo `T`, and there are
`dim V − dim T = dim X` of them (`dim_split`). So they form a ℚ-basis of `X`. By block Gram–Schmidt,
`Gram(a,c) = Gram(a)·Gram(q_T c)`, so `Gram(q_T c) = H V / H T`. The rational number `H V / H T`,
cast to ℝ, equals `exp(2(ld V − ld T))`.
Lean source in the real setting: Blackthorn `Submission/SubLattice.lean:425`
`determinant_quot_generic` (`det quotLattice ℒ S = det ℒ / det ℒ'` for primitive `ℒ'`, with
`S = realSpan ℒ'`).

**Edge cases.** `T = V`: `X = ⊥`, `Q = {0}`, the empty basis has Gram determinant 1, and `t = 0`.
`T = ⊥`: `coprojU ⊥ = id`, `X = V`, and the statement says `exp(2 ld V)` is the Gram determinant of
`Λ(V)`. `V = ⊥` and `m = 0` are trivial.
Note: the case `T = ⊥` **forces `H` to be the model height**. So `AllInputs.D` is uniquely the
intended `H`, and the inputs cannot be met by some degenerate height.

**Exact check:** 536 random pairs `T ≤ V` in ℚ^2 to ℚ^4. In each: the HNF basis of `ℤ-span(q_T Λ(V))`
has exactly `dim X` vectors, they lie in `V ∩ T^⊥`, and `Gram · H T = H V` holds exactly. In 365
cases a random element of `q_T Λ(V)` was confirmed to lie in the ℤ-span of the computed basis.

**Verdict: FAITHFUL.**

## (iv) `DualVolIdentity` (DualInputs.lean)

**Lean.** For every `m` and rational `T ≤ V`: `Vol (Adual V) (V ⊓ orth T) (ld T − ld V)`, where
`Adual V = {z ∈ V : ⟨z,b⟩ ∈ ℤ for all b ∈ Λ(V)}`. The required Gram determinant is `H T / H V`,
which may be below 1, so `t` may be negative. Nothing forbids that.

**Model proof.** For `z ∈ X = V ∩ T^⊥` and `b ∈ Λ(V)`, `⟨z,b⟩ = ⟨z, q_T b⟩`. So
`Adual V ∩ X = (q_T Λ(V))^*`, the dual of `Q(T,V)` taken inside `X`. The dual basis of the rational
basis `q_T c` from (ii) is rational, its ℤ-span is exactly that dual, and its Gram determinant is
`1/Gram(q_T c) = H T / H V`.
Lean source: Blackthorn `HadamardCount/LatticePoints/DualInSpan.lean:801` `dual_coarea_det_orth`.
With `ℒ = Λ(V)` and `M = Λ(T)` primitive, it gives
`det(dualInSpan ℒ ∩ (span M)^⊥) = det M / det ℒ`.

**Edge cases.** `T = V`: `X = ⊥` and `Adual V ∩ ⊥ = {0}` (since `0 ∈ Adual V`), so `t = 0`.
`T = ⊥`: `X = V` and the covolume is `1/det Λ(V)`.

**Exact check:** in the same 536 cases, `Adual V ∩ X` was computed independently of the projection
argument: write `z = yX` and require `⟨z, b_i⟩ ∈ ℤ`, so that `y` ranges over the dual of the row
lattice of `[⟨b_i, x_j⟩]`. In every case `Gram(basis) · H V = H T` held exactly, and every basis
vector had integer pairings with `Λ(V)`.

**Verdict: FAITHFUL.**

## (iii) `BallEstimate` (Inputs.lean)

**Lean.** For every `m`, every rational `B ≤ ℚ^m`, every set `G ⊆ ℚ^m`, and reals `N, h, D` with
`0 < N`, `1 ≤ h`, `1 ≤ D` and `(m : ℝ) ≤ h·N`; for every finite `P ⊆ G` with
`((dot z z : ℚ) : ℝ) ≤ 4N` for all `z ∈ P`; if `Lower G B (log D)`, then
`log max(1, |P|) ≤ c1·(N/D²)·log(3hD²)`, where `c1 = 1 + 4(8πe + 12)`.
This is a closed proposition: it does not mention `HeightData`. The ball is centred at the origin,
has radius `2√N`, and is closed (weak inequality).

**True?** Yes. It is a special case of Blackthorn's Proposition 2.3 (2.1), proved in Lean as
`log_card_ball_le : LogCardBallLe` (`HadamardCount/LatticePoints/BinomialBound.lean:77`). The
statement is at `HadamardCount/Statements/LatticePoints.lean:303`.

**Conversion steps** from Blackthorn's real setting, with `E = EuclideanSpace ℝ (Fin m)`:
1. Apply `Lower` at `X = B`. This gives `b : Fin (dim B) → ℚ^m`, ℚ-independent, with ℤ-span
   `G ∩ B = G`.
2. `ι ∘ b` is ℝ-independent, because the rank of a rational matrix does not depend on the field. Let
   `V = span_ℝ(ι b)` and `b'` the induced `Basis (Fin (dim B)) ℝ V`. Then
   `span ℤ (range b')`, viewed in `E`, is `ι(G)`.
3. `CovolumeLowerBound (span ℤ range b') D` follows via `weaklyStableGram_iff_covolumeLowerBound`
   (`LatticePoints/Gaussian/GramCovolume.lean:83`) from `WeaklyStableGram D`. Take any family
   `u = ι g`, with `g_i ∈ G` and positive Gram determinant. Then `g` is ℚ-independent and spans a
   rational `X ≤ B`. `Lower` gives `Vol G X t` with `t ≥ k·log D`. `ℤg` has full rank in `G ∩ X`, so
   `Gram(g) = [G∩X : ℤg]²·e^{2t} ≥ D^{2k}`. Also `D > 0`.
4. Rank: `k = dim B ≤ m ≤ hN`.
5. Take translate `x = 0`, centre `c = 0`, `A = 2`, `r = 2√N` (so `r ≤ A√N`). For `z ∈ P`,
   `‖ι z‖² = dot z z ≤ 4N`, so `ι(P)` lies in `ambientTranslateBall`.
6. Finiteness is needed because `Set.ncard` of an infinite set is 0. The ball set is finite: the
   lattice is discrete and the ball is compact (`stable_ball_finite`,
   `Counting/SingleScale/StableBallCount.lean:38`, or the same argument). `ι` is injective, so
   `|P| ≤ ncard`.
7. Monotonicity of `log max(1, ·)`. `ballCountConstant 2 = 1 + (8πe+12)·4 = c1`. `0 < N` implies
   `0 ≤ N`.

**Edge cases.**
- If `G` is empty, `Lower` fails, because `Vol G ⊥ 0` needs `0 ∈ G`. The implication is then
  vacuous, and this does not make the input unsatisfiable.
- `B = ⊥` or `m = 0`: `P ⊆ {0}`, the left side is 0, and the right side is at least 0 because
  `3hD² ≥ 3`.
- N tiny relative to m: `h ≥ m/N` is forced. If `4N < D²`, every nonzero point has norm at least
  `D > 2√N`, so `|P| ≤ 1`.
- `D = 1`: the weakly stable case.

**Exact sanity** (`fid_ball_cat.py`): for `G = D·ℤ^m`, m ≤ 3, D ∈ {1, 1.5, 2},
N ∈ {0.1, …, 8}, and `h = max(1, m/N)`, the largest ratio of left side to right side was 0.0067.
The rational lattice with basis `(1,0), (½,1)`, which is weakly stable with `D = 1`, also passed.
These checks only show that nothing is mis-scaled; the constant 322 is generous.

**Verdict: FAITHFUL** (a true theorem; a corollary of a proved Blackthorn theorem).

## (v) `CatalogueEstimate` (DualInputs.lean)

**Lean.** For every `m ≥ 3`, real `R > 1`, natural `k ≥ 1`, real `w ≥ 0`, rational `B`, set `G`
with `Lower G B (−log R)` (every rank-`j` sublattice of `G` has covolume at least `R^{−j}`), and
finite `P` such that every `z ∈ P` satisfies:
- `z ∈ G` and `dot z z ≤ m` (in ℚ); and
- there exist a rational `X ≤ B` and a real `t` with `z ∈ X`, `dim X < k` (strict), `Vol G X t`
  and `t + dim X·log R ≤ w`;

we have `(|P| : ℝ) ≤ dualBound m k w R`. Here `dualBound` is a verbatim copy of Blackthorn's
`dualBound` (`Counting/Multiscale/MultiscalePrefixes.lean:568`): the same `let`s, the same
`((4 * N_row + 2 : ℕ) : ℝ)` cast, and `n` set to the ambient `m`.

**True?** Yes. It is a corollary of the general theorem
`small_sublattice_vectors_ncard_le_of_short_vectors`
(`Counting/SingleScale/StableBallCount.lean:330`), with the hypothesis `hshort` supplied by
`exists_catalogue_span_vectors` (`Counting/Multiscale/MultiscaleStages.lean:43`). This is exactly
how Blackthorn proves `dual_catalogue_finite_and_bound` (`MultiscalePrefixes.lean:604`) for his
specific `A = dualScaled R L`. The general theorem needs only that `A` is discrete, has rank at most
`n`, and that every discrete sublattice has `determinant ≥ 1`. So the quantification over all
rational `G` satisfying `Lower` is covered, not only the instances used downstream.

**Conversion steps:**
1. Let `A = (R·ι)(G) ≤ E`. This is the ℤ-span of the ℝ-independent family `R ι b` (with `b` from
   `Lower` at `X = B`), so it is discrete.
2. `hrank` is `lattice_rank_le` (`Counting/SingleScale/LargestMinimizer.lean:211`).
3. `hstab`: a discrete `A' ≤ A` equals `R ι(G')` with `G' ≤ G` of rank `j`, spanning a rational
   `X' ≤ B`. From `Lower`: `Gram(G ∩ X') = e^{2t} ≥ R^{−2j}`. By the index, `Gram(G') ≥ Gram(G∩X')`.
   So `determinant A' = R^j·√Gram(G') ≥ 1`. For `A' = ⊥`, `determinant ⊥ = √det(0×0) = 1`
   (`vendor/.../ChallengeDeps.lean:46`).
4. `hshort := exists_catalogue_span_vectors A hstab` with `k₀ = k`, which gives `L = 33 e^w √k`.
   `C_ball` then matches, and `R_row = R√m` gives `N_row = ⌈R√m⌉ + 1`, matching `dualBound`.
5. For `z ∈ P` with witness `(X, t)`, let `M = R ι(G ∩ X)`, the ℤ-span of `R ι c` where `c` is the
   `Vol` basis. Then `M ≤ A`, `R ι z ∈ M`, `finrank M = dim X < k`, and
   `determinant M = R^{dim X}·e^t ≤ e^w`. For the last equality, the Gram determinant does not
   depend on the ℤ-basis (`det_eq_sqrt_gram_any_basis`, `Uncrossing.lean:193`). Also
   `‖R ι z‖ = R√(dot z z) ≤ R√m`. So `R ι z ∈ shortSublatticeVectors A k w (R√m)`.
6. `z ↦ R ι z` is injective because `R ≠ 0`. The set `F` is finite, so
   `|P| ≤ F.ncard ≤ dualBound m k w R`.
   The hypotheses `m ≥ 3`, `k ≥ 1` and `w ≥ 0` are unused. They are extra hypotheses and only weaken
   the input.

**Edge cases.**
- `k = 1` forces `X = ⊥`, so `P ⊆ {0}` and `|P| ≤ 1 ≤ dualBound`.
- `z = 0` is witnessed by `X = ⊥` only if `0 ≤ w`, and `w ≥ 0` is assumed. In any case, step 5 uses
  the given witness directly.
- `R = 1` is excluded (`1 < R`). The general theorem does not need `R > 1`.
- Empty `P` is trivial.
- `G` empty makes `Lower` false, so the statement holds vacuously.

**Exact sanity:** `log dualBound(3,1,0,1.01) ≈ 3.3·10^6`, while
`log #{z ∈ ℤ^3 : |z|² ≤ 3} ≤ 3.3`. The bound is very loose and cannot fail at small sizes.
Enumeration cannot test it meaningfully; its truth rests on Blackthorn's proved theorem.

**Verdict: FAITHFUL.**

## Summary table

| input | plain statement | true in model? | source / Blackthorn decl (file:line) | conversion steps | verdict |
|---|---|---|---|---|---|
| (i) HeightData | ℕ-valued `H` on rational subspaces of every ℚ^m with `H ≥ 1`, `H(E_J) = 1`, and `H(V∩W)H(V+W) ≤ H(V)H(W)` | yes, `H` = Gram determinant of `Λ(V)` | Stuhler; `Submission/Uncrossing.lean:489` `uncrossing_det` | square it; add `Λ(V)+Λ(W) ⊆ Λ(V+W)` of full rank | FAITHFUL |
| (ii) QuotVol | for `T ≤ V`, `q_T Λ(V)` is the ℤ-span of a rational basis of `V ∩ T^⊥` with Gram determinant `H V/H T` | yes; `T = ⊥` forces `H` to be the model | `Submission/SubLattice.lean:425` `determinant_quot_generic` | extend a basis of the primitive `Λ(T)`; block Gram–Schmidt | FAITHFUL |
| (iii) BallEstimate | `G` an `e^{log D}`-weakly stable rational lattice in `B`, `m ≤ hN`: points of norm² ≤ 4N have `log max(1,|P|) ≤ c1 (N/D²) log(3hD²)` | yes (closed theorem) | `LatticePoints/BinomialBound.lean:77` `log_card_ball_le` (statement `Statements/LatticePoints.lean:303`) | steps 1–7 above: ι-embedding, basis from `Lower`, Gram form of weak stability, A=2, x=c=0, finiteness, injectivity | FAITHFUL |
| (iv) DualVolIdentity | for `T ≤ V`, `Λ(V)^* ∩ T^⊥` is the ℤ-span of a rational basis of `V ∩ T^⊥` with Gram determinant `H T/H V` | yes | `LatticePoints/DualInSpan.lean:801` `dual_coarea_det_orth` | `Adual V ∩ X = (q_T Λ(V))^*`; dual basis | FAITHFUL |
| (v) CatalogueEstimate | `G` with sublattice covolumes ≥ `R^{−j}`: the points of norm² ≤ m that lie in some sublattice of rank `< k` with `log covol + rank·log R ≤ w` number at most `dualBound m k w R` | yes (closed theorem) | `Counting/SingleScale/StableBallCount.lean:330` `small_sublattice_vectors_ncard_le_of_short_vectors` + `Counting/Multiscale/MultiscaleStages.lean:43` `exists_catalogue_span_vectors` | steps 1–6 above: scale by R, hstab from `Lower`, M = Rι(G∩X), injectivity | FAITHFUL |

## Joint satisfiability

`AllInputs` has five fields. `ball` and `catalogue` are closed propositions that do not depend on `D`.
Both are true theorems, by the conversions above from proved Blackthorn declarations, so they are
inhabited independently of everything else. `D`, `quot_vol` and `dual_vol` interact. `QuotVol` at
`T = ⊥` forces `exp(2·ld V) = det Gram Λ(V)`, so the only possible `D` is the Gram-determinant
height, `H V = (det Λ(V))²`. That height satisfies the three `HeightData` laws (i), `QuotVol` (ii)
and `DualVolIdentity` (iv) at once, as shown above.

I found no quantifier that makes an input unsatisfiable:
- `Vol` is required only for `G = Q(T,V)` or `G = Adual V` with `X = V ∩ T^⊥`, and both are
  rational lattices of full rank in `X`.
- `Lower`, the quantifier over all rational `X ≤ B`, appears only as a hypothesis of (iii) and (v).
  It is satisfiable, for example by `G = Λ(B)` with `D = 1`.
- No input quantifies over all `G` in a positive position.
- The constants `c1` and `dualBound` are Blackthorn's exactly.

**Assuming the classical theorems (Stuhler's inequality, the quotient and dual coarea identities) and
Blackthorn's proved Lean theorems, `AllInputs` is inhabited by the intended model, and the model is
its only possible `D`.** I did not build any Lean. The conversions from Blackthorn's real-lattice
statements to these rational ones are paper proofs here, not machine-checked.

## Exact required fixes

None needed for soundness. Optional, for clarity only:
1. The `Inputs.lean` docstring for `BallEstimate` says "rank at most `m`". The Lean hypothesis is
   `m ≤ h N`, so the rank `dim B ≤ m` is implicit. That reading is correct; a comment saying that
   rank `≤ m ≤ hN` is how Blackthorn's `k ≤ hN` is met would help a reader.
2. `CatalogueEstimate` carries the unused hypotheses `3 ≤ m`, `1 ≤ k`, `0 ≤ w`. They are harmless
   and only weaken the input.

VERDICT: INPUTS-SOUND

## Appendix: comparison with the earlier review (`fidelity-L4plus-inputs.md`, read after the verdict)

The two reviews reach the same verdict on all five inputs (FAITHFUL) and the same conclusions on
joint satisfiability. Both find that `QuotVol` at `T = ⊥` pins `H` to the true height, and that
`Lower` is satisfiable because `X` ranges over rational subspaces only. There is no substantive
disagreement. The differences:

1. **Object reviewed.** The earlier review checked the *plan* (`L4-plus-plan.md`) against
   `Level/Defs.lean` of the main Lean repository. This review checked the Lean text of the inputs
   themselves at d0827a4 on `l4` (`Height.lean`, `Inputs.lean`, `DualInputs.lean`, `Assemble.lean`).
   The Lean statements match the plan's statements as the earlier review describes them. I found no
   change of quantifier, inequality or constant between the two.
2. **Sources cited for (i) and (ii).** For Stuhler I cite `uncrossing_det` (vendor `Uncrossing.lean:489`);
   the earlier review cites `uncrossing_log_det_rank` (LargestMinimizer.lean:291). For the quotient
   identity I cite `determinant_quot_generic` (vendor `SubLattice.lean:425`); the earlier review cites
   `det_intermediate_mul` (vendor `Filtration.lean:1089`). Either works. In each case the two
   declarations give the same identity.
3. **Catalogue, rank-zero case.** The earlier review says `X = 0` "needs `w ≥ 0` and `k ≥ 1`". I
   agree that `w ≥ 0` is what makes `X = ⊥` a valid witness. But the bridge maps each `z` through
   its own given witness, so the conversion itself never uses `w ≥ 0` or `k ≥ 1`. This is a minor
   difference of emphasis, not of truth.
4. **D1 arithmetic** (`m0 = 3`, `Cnu = 10^7`) was not among my five inputs. `log_dualBound_le` is
   proved in Lean in `DualBound.lean`, so it is not an input. I did not re-check it numerically.
5. **Stuhler bridge detail.** The earlier review records the `primitiveClosure` step (H3); I record
   the equivalent step that the full-rank inclusion `Λ(V)+Λ(W) ⊆ Λ(V+W)` lowers the determinant.
   These are the same step.
