# L4+ packages B and D1: report

Branch `l4-plus-b`, code commit e238ca1 (on green f380e5e). CI run 50523352443 (workflow_dispatch): success on the first run (1 of 12 used). The log shows "Built LocalCount.L4Plus.ProjOrth", "...ImageCard", "...DualBound". Axioms (via `#print axioms` at the end of each module): standard only (`ImageCard` prints `choice` for `Classical.choice` because of `open Classical`). No sorry, admit, native_decide, axiom, unsafe, implemented_by.

## Files
- `lean/LocalCount/L4Plus/ProjOrth.lean` (namespace `LocalCount.L4Plus.Proj`)
- `lean/LocalCount/L4Plus/ImageCard.lean` (same namespace)
- `lean/LocalCount/L4Plus/DualBound.lean` (namespace `LocalCount.L4Plus`)
- `lean/L4PlusBAudit.lean` (not built by the current workflow; the in-module `#print axioms` lines serve as the CI evidence)
- imports added to `lean/LocalCount.lean`

## Statements (`dot u v := ∑ i, u i * v i`, `Vec m = Fin m → ℚ`)
- `mem_orth : x ∈ orth U ↔ ∀ u ∈ U, dot u x = 0`
- `projU U, coprojU U : Vec m →ₗ[ℚ] Vec m`, `coprojU U = LinearMap.id - projU U`
- `projU_mem : projU U x ∈ U`; `coprojU_mem_orth : coprojU U x ∈ orth U`
- `proj_unique : a ∈ U → b ∈ orth U → a + b = x → a = projU U x ∧ b = coprojU U x`
- `projU_of_mem`, `projU_eq_zero_iff : projU U x = 0 ↔ x ∈ orth U`, `coprojU_eq_zero_iff : coprojU U x = 0 ↔ x ∈ U`
- `ker_projU : ker (projU U) = orth U`, `ker_coprojU : ker (coprojU U) = U`
- `dot_self_split` (Pythagoras), `dot_projU_le`, `dot_coprojU_le`, `normSq_eq_dot : (normSq y : ℚ) = dot (toVec y) (toVec y)`
- `sup_inf_orth : T ≤ V → T ⊔ (V ⊓ orth T) = V`; `inf_inf_orth_eq_bot : T ⊓ (V ⊓ orth T) = ⊥`; `dim_split : T ≤ V → dim V = dim T + dim (V ⊓ orth T)`
- `inf_orth_inf_orth : X ≤ V → V ⊓ orth (V ⊓ orth X) = X`
- `card_image_eq_of_rel (F) (f g) (h : ∀ a ∈ F, ∀ b ∈ F, f a = f b ↔ g a = g b) : (F.image f).card = (F.image g).card`
- `classesMod_eq_card_coproj`: `classesMod F X = (F.image fun y => coprojU X (toVec y)).card`
- `classesMod_eq_card_coproj_sub` (quot_count row): `classesMod F X = (F.image fun y => coprojU X (toVec y - toVec y₀)).card`
- `classesMod_orth_eq_card_proj` (cheap_classes row): `classesMod F (orth X) = (F.image fun y => projU X (toVec y)).card`
- `dualBound` copied from Blackthorn `MultiscalePrefixes.lean:568` (same lets, same coercions; `dualBound_eq` is `rfl`)
- `log_dualBound_le (m) (hm : 3 ≤ m) (R) (hR2 : 2 ≤ R) (hR : R ≤ 2 * Real.log (3*m)^2) : Real.log (dualBound m ⌊(m:ℝ)^((1:ℝ)/10)⌋₊ (Real.log m / 10) R) ≤ 10000000 * (m:ℝ)^((2:ℝ)/5) * Real.log (3*m)^4`

## Deviations
- Used the crude constants (log 18 ≤ 17 via log x ≤ x - 1); the 10^7 target still holds (coefficient total 3,920,422).
- `#print axioms` lines also sit at the end of the modules, because `L4PlusBAudit.lean` is not built by the workflow and `.github/` was off limits.
- Own sub-namespace `LocalCount.L4Plus.Proj` for projection names to avoid collisions with package A; `ImageCard` imports `ProjOrth`.
- Two lint warnings (`<;>` replaceable by `;`) in DualBound; harmless.

## Remaining work
- Package C and D2 must apply these: `quot_count` via `classesMod_eq_card_coproj_sub` (kernel U), `cheap_classes` via `classesMod_orth_eq_card_proj` (kernel U^⊥). Cheap-class bound `Cnu = 10^7`, `m0 = 3` follow from `log_dualBound_le` plus `Real.exp_log`.
- Note `dim_split`/`inf_orth_inf_orth` give the `V = T ⊕ (V ∩ T^⊥)` and `V ∩ (V ∩ X^⊥)^⊥ = X` facts the plan's C and D2 need.
