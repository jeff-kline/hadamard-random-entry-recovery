# L4+ package E report: assembly of `LatticeFacts`

Branch `l4-plus`, base 1493964 (merge of C and D2; its run 50529229803 was green, so no merge clash). Code commit: see `git log` (Assemble.lean, workflow, audit, import). CI run **50530765192** (workflow_dispatch on `l4-plus`), conclusion success, first run (1 of 12 used, no stalls).

Evidence in the log: step "Build LocalCount" shows `Built LocalCount.L4Plus.Assemble`. The strict step "L4+ package A standalone (always strict)" runs `closure.sh LocalCount.L4Plus.Assemble`, the placeholder grep over that closure, `lake build LocalCount.L4Plus.Assemble` (already built, so it prints no second "Built" line), `L4PlusAudit.lean`, and requires an axiom line for each principal declaration. It ends with "L4+ package A: placeholder-free closure, standard axioms only."

## Files
`lean/LocalCount/L4Plus/Assemble.lean` (new), import in `lean/LocalCount.lean`, `lean/L4PlusAudit.lean` (import, `#print` of Inputs/AllInputs and every referenced predicate, axiom lines), `.github/workflows/lean.yml` (strict step only: closure and build target Assemble, axiom check list extended).

## Results
- `D2_Vol_eq`, `D2_Lower_eq`: `D2.Vol G X t ↔ Vol G X t` and likewise for Lower, by `Iff.rfl`; `D2_Vol_eq'`, `D2_Lower_eq'` are the equalities of predicates by `rfl`. So the two definitions are definitionally equal.
- `D2_Lam_eq : D2.Lam V = Lam V` (set equality, integer coordinates versus image of an `IVec`), proved by `choose`/`funext`.
- `AllInputs`: exactly `D : HeightData`, `quot_vol : QuotVol D`, `ball : BallEstimate`, `dual_vol : D2.DualVolIdentity D`, `catalogue : D2.CatalogueEstimate`. It is a `Type` (it holds `D`).
- `toLatticeFacts (b : AllInputs) : LatticeFacts` with `ldet := D.ld`, `Phi := D.Phi`, `U := D.U`, `m0 := 3`, `Cnu := 10000000`, `quot_count := quot_count b.D ⟨quot_vol, ball⟩`, `cheap_classes := D2.cheap_classes b.D dual_vol catalogue`, and the eight ldet/minimizer fields from package A.
- Projection lemmas (all `rfl`): `toLatticeFacts_ldet`, `_Phi`, `_U`, `_m0`, `_Cnu`, `_Cheap` (iff with `CheapWith b.D.Phi b.D.U`). `toLatticeFacts_ldet_eq` (ldet V = log (H V) / 2) was written but is not in the audit.

## Regression tests (plan section 6), as theorems about `toLatticeFacts b`
Done: `toLatticeFacts_U_one_E` (U at R=1 on a coordinate space), `toLatticeFacts_U_one_E_zero` (m = 0), `toLatticeFacts_quot_count_empty` (empty F: left side is 0, and the field applies), `toLatticeFacts_quot_count_neg` (negative r: the field applies and the bound equals the one at -r).
Skipped: singleton F, affine coset missing zero, zero rank drop, real/natural floor transition (not cheap from the existing lemmas; the cheap-class floors are inside `cheap_classes_bound`).

## Deviations
- `Cnu := 10000000` (the literal in `D2.cheap_classes`), not `10^7`; `toLatticeFacts_Cnu` states the literal.
- `AllInputs.toInputs` is a `def` returning a `Prop` proof; the linter warns (use `theorem`). Other warnings: unused `{m}` binder names in the `toLatticeFacts` fields. None are errors.
- No difference between the C and D2 definitions beyond the `Lam` presentation. No defect found in existing L4Plus files.
- The "Built ... Assemble" line is in the `Build LocalCount` step, not repeated in the strict step.
- `AllInputs` is satisfied by none of this: a constant height 1 meets the `HeightData` laws, and the four input predicates are assumptions. Axiom lists say nothing about whether they are satisfiable.

## Axioms (strict step, verbatim)
Every line below reads `[propext, Classical.choice, Quot.sound]`:
    info: LocalCount/L4Plus/QuotCount.lean:153:0: 'LocalCount.L4Plus.lower_quot' depends on axioms: [propext, choice, Quot.sound]
    info: LocalCount/L4Plus/QuotCount.lean:154:0: 'LocalCount.L4Plus.quot_count' depends on axioms: [propext, choice, Quot.sound]
    info: LocalCount/L4Plus/CheapClasses.lean:136:0: 'LocalCount.L4Plus.D2.cheap_classes_bound' depends on axioms: [propext, choice, Quot.sound]
    info: LocalCount/L4Plus/CheapClasses.lean:137:0: 'LocalCount.L4Plus.D2.cheap_classes' depends on axioms: [propext, choice, Quot.sound]
    'LocalCount.L4Plus.lower_quot' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.quot_count' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2_Vol_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2_Lower_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2_Vol_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2_Lower_eq'' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2_Lam_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_ldet' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_Phi' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_U' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_m0' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_Cnu' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_Cheap' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_U_one_E' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_U_one_E_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_quot_count_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.toLatticeFacts_quot_count_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
    'LocalCount.L4Plus.D2.cheap_classes' depends on axioms: [propext, Classical.choice, Quot.sound]

## `#print` output (verbatim from the CI log, run 50530765192)

```
structure LocalCount.L4Plus.AllInputs : Type
number of parameters: 0
fields:
  LocalCount.L4Plus.AllInputs.D : HeightData
  LocalCount.L4Plus.AllInputs.quot_vol : QuotVol self.D
  LocalCount.L4Plus.AllInputs.ball : BallEstimate
  LocalCount.L4Plus.AllInputs.dual_vol : D2.DualVolIdentity self.D
  LocalCount.L4Plus.AllInputs.catalogue : D2.CatalogueEstimate
constructor:
  LocalCount.L4Plus.AllInputs.mk (D : HeightData) (quot_vol : QuotVol D) (ball : BallEstimate)
    (dual_vol : D2.DualVolIdentity D) (catalogue : D2.CatalogueEstimate) : AllInputs
structure LocalCount.L4Plus.Inputs (D : HeightData) : Prop
number of parameters: 1
fields:
  LocalCount.L4Plus.Inputs.quot_vol : QuotVol D
  LocalCount.L4Plus.Inputs.ball : BallEstimate
constructor:
  LocalCount.L4Plus.Inputs.mk {D : HeightData} (quot_vol : QuotVol D) (ball : BallEstimate) : Inputs D
def LocalCount.L4Plus.QuotVol : HeightData → Prop :=
fun D => ∀ {m : ℕ} (T V : LocalCount.Level.Sub m), T ≤ V → Vol (Q T V) (V ⊓ LocalCount.Level.orth T) (D.ld V - D.ld T)
def LocalCount.L4Plus.BallEstimate : Prop :=
∀ {m : ℕ} (B : LocalCount.Level.Sub m) (G : Set (LocalCount.Level.Vec m)) (N h D : ℝ),
  0 < N →
    1 ≤ h →
      1 ≤ D →
        ↑m ≤ h * N →
          ∀ (P : Finset (LocalCount.Level.Vec m)),
            ↑P ⊆ G →
              (∀ z ∈ P, ↑(Proj.dot z z) ≤ 4 * N) →
                Lower G B (Real.log D) →
                  Real.log (max 1 ↑P.card) ≤ LocalCount.Level.c1 * (N / D ^ 2) * Real.log (3 * h * D ^ 2)
def LocalCount.L4Plus.Vol : {m : ℕ} → Set (LocalCount.Level.Vec m) → LocalCount.Level.Sub m → ℝ → Prop :=
fun {m} G X t =>
  ∃ b,
    LinearIndependent ℚ b ∧
      Submodule.span ℚ (Set.range b) = X ∧ ↑(Submodule.span ℤ (Set.range b)) = G ∩ ↑X ∧ ↑(gramDet b) = Real.exp (2 * t)
def LocalCount.L4Plus.Lower : {m : ℕ} → Set (LocalCount.Level.Vec m) → LocalCount.Level.Sub m → ℝ → Prop :=
fun {m} G B a => G ⊆ ↑B ∧ ∀ X ≤ B, ∃ t, Vol G X t ∧ ↑(LocalCount.Level.dim X) * a ≤ t
def LocalCount.L4Plus.Lam : {m : ℕ} → LocalCount.Level.Sub m → Set (LocalCount.Level.Vec m) :=
fun {m} V => {y | y ∈ V ∧ ∃ z, LocalCount.Level.toVec z = y}
def LocalCount.L4Plus.Q : {m : ℕ} → LocalCount.Level.Sub m → LocalCount.Level.Sub m → Set (LocalCount.Level.Vec m) :=
fun {m} T V => ⇑(Proj.coprojU T) '' Lam V
def LocalCount.L4Plus.gramDet : {m k : ℕ} → (Fin k → LocalCount.Level.Vec m) → ℚ :=
fun {m k} b => (Matrix.of fun i j => Proj.dot (b i) (b j)).det
def LocalCount.L4Plus.dualBound : ℕ → ℕ → ℝ → ℝ → ℝ :=
fun n k₀ w R =>
  have σ := 10 * (Real.log ↑n + 2);
  have spanRadius := 33 * Real.exp w * √↑k₀;
  have C_ball := 3 / 2 * Real.exp (Real.pi * σ ^ 2 * spanRadius ^ 2);
  have N_row := ⌈R * √↑n⌉₊ + 1;
  ↑k₀ * C_ball ^ k₀ * ↑(4 * N_row + 2) ^ k₀
def LocalCount.L4Plus.D2.DualVolIdentity : HeightData → Prop :=
fun D =>
  ∀ {m : ℕ} (T V : LocalCount.Level.Sub m), T ≤ V → D2.Vol (D2.Adual V) (V ⊓ LocalCount.Level.orth T) (D.ld T - D.ld V)
def LocalCount.L4Plus.D2.CatalogueEstimate : Prop :=
∀ (m : ℕ),
  3 ≤ m →
    ∀ (R : ℝ),
      1 < R →
        ∀ (k : ℕ),
          1 ≤ k →
            ∀ (w : ℝ),
              0 ≤ w →
                ∀ (B : LocalCount.Level.Sub m) (G : Set (LocalCount.Level.Vec m)),
                  D2.Lower G B (-Real.log R) →
                    ∀ (P : Finset (LocalCount.Level.Vec m)),
                      (∀ z ∈ P, z ∈ G ∧ Proj.dot z z ≤ ↑m) →
                        (∀ z ∈ P,
                            ∃ X ≤ B,
                              ∃ t,
                                z ∈ X ∧
                                  LocalCount.Level.dim X < k ∧
                                    D2.Vol G X t ∧ t + ↑(LocalCount.Level.dim X) * Real.log R ≤ w) →
                          ↑P.card ≤ dualBound m k w R
def LocalCount.L4Plus.D2.Vol : {m : ℕ} → Set (LocalCount.Level.Vec m) → LocalCount.Level.Sub m → ℝ → Prop :=
fun {m} G X t =>
  ∃ b,
    LinearIndependent ℚ b ∧
      Submodule.span ℚ (Set.range b) = X ∧
        ↑(Submodule.span ℤ (Set.range b)) = G ∩ ↑X ∧ ↑(Matrix.of fun i j => Proj.dot (b i) (b j)).det = Real.exp (2 * t)
def LocalCount.L4Plus.D2.Lower : {m : ℕ} → Set (LocalCount.Level.Vec m) → LocalCount.Level.Sub m → ℝ → Prop :=
fun {m} G B a => G ⊆ ↑B ∧ ∀ X ≤ B, ∃ t, D2.Vol G X t ∧ ↑(LocalCount.Level.dim X) * a ≤ t
def LocalCount.L4Plus.D2.Lam : {m : ℕ} → LocalCount.Level.Sub m → Set (LocalCount.Level.Vec m) :=
fun {m} X => {v | v ∈ X ∧ ∀ (i : Fin m), ∃ n, v i = ↑n}
def LocalCount.L4Plus.D2.Adual : {m : ℕ} → LocalCount.Level.Sub m → Set (LocalCount.Level.Vec m) :=
fun {m} V => {z | z ∈ V ∧ ∀ b ∈ D2.Lam V, ∃ n, Proj.dot z b = ↑n}
toLatticeFacts : AllInputs → LocalCount.Level.LatticeFacts
```
