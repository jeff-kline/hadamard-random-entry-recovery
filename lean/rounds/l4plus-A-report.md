# L4+ package A report

Branch `l4-plus`, based on f380e5e. Code commit: first push (see `git log`). CI run: **50521685394** (workflow_dispatch on `l4-plus`), conclusion success. 1 of 12 runs used, no stalls.

Evidence in the run log:
- Step "Build LocalCount": `Built LocalCount.L4Plus.Height` and `Built LocalCount.L4Plus.Minimizer`.
- Step "L4+ package A standalone (always strict)": closure grep clean, `Build completed successfully`, and every audited declaration reports `[propext, Classical.choice, Quot.sound]`.
- Existing steps (Theorem 1.9, decision trees, sparse range, final placeholder/axiom check) all pass.

Files: `lean/LocalCount/L4Plus/Height.lean`, `lean/LocalCount/L4Plus/Minimizer.lean`, `lean/L4PlusAudit.lean`; imports added to `lean/LocalCount.lean`; one new step in `.github/workflows/lean.yml`. Imports: `LocalCount.Level.Defs` and Mathlib only.

## Inputs

`HeightData`: `H : ∀ {m}, Sub m → ℕ`, `one_le : 1 ≤ H V`, `coord : H (E J) = 1`, `submod : H (V ⊓ W) * H (V ⊔ W) ≤ H V * H W`. `D.ld V = Real.log (H V) / 2`. The theorems use nothing else: no assumed minimum, no finite sublevels, no coordinate contraction, no chosen family.

## Types against `LatticeFacts` fields

Each theorem takes `D : HeightData` first. Field text is the `LatticeFacts` field with `L.ldet := D.ld`, `L.Phi := D.Phi`, `L.U := D.U`.

| field | theorem type (as printed by `#check`) | match |
|---|---|---|
| ldet_bot | `∀ {m}, D.ld ⊥ = 0` | exact |
| ldet_nonneg | `∀ {m} (V : Sub m), 0 ≤ D.ld V` | exact |
| ldet_coord | `∀ {m} (V : Sub m) (J : Finset (Fin m)), D.ld (V ⊓ E J) ≤ D.ld V` | exact |
| Phi_le | `∀ {m} (R : ℝ), 1 ≤ R → ∀ (W V : Sub m), V ≤ W → D.Phi R W ≤ pot D.ld R V` | exact |
| U_le | `∀ {m} (R : ℝ), 1 ≤ R → ∀ (W : Sub m), D.U R W ≤ W` | exact |
| pot_U | `∀ {m} (R : ℝ), 1 ≤ R → ∀ (W : Sub m), pot D.ld R (D.U R W) = D.Phi R W` | exact |
| U_largest | `∀ {m} (R : ℝ), 1 ≤ R → ∀ (W V : Sub m), V ≤ W → pot D.ld R V = D.Phi R W → V ≤ D.U R W` | exact |
| U_mono | `∀ {m} (R : ℝ), 1 ≤ R → ∀ (W' W : Sub m), W' ≤ W → D.U R W' ≤ D.U R W` | exact |

Not fields, also proved: `pot_submod` (submodularity of `pot D.ld R`, any real R), `exists_largest_minimizer`, `U_unique`, and the regression tests `U_one_E : D.U 1 (E J) = E J` and `U_one_E_zero` (m = 0). Internal general versions (`*_gen`) hold for every real R; the field versions add the unused hypothesis `1 ≤ R`.

Fields not matched here: none of the eight A-owned fields. `Phi` and `U` are `def`s on `HeightData`, with the implicit `m` as in the field type (`D.U R W`).

## Deviations

- `ldet_coord` is proved by the height inequality with W = E J and `H (V ⊔ E J) ≥ 1`, not by a coarea argument (as the plan says).
- Field theorems are stated with `D` explicit, so filling a `LatticeFacts` needs `fun {m} => D.ld`, etc. The later assembly must use `ldet := fun {m} V => D.ld V`.
- Warnings (not errors): `dif_pos` deprecated in favour of `dite_eq_left` (Minimizer.lean line 59), and an unused `first` fallback at line 35. Left alone to save a CI run.
- The strict step checks axiom lists by set (standard three only) rather than the exact three-item string, and also bans `unsafe` and `implemented_by`.
- A constant height 1 satisfies the inputs, so package A does not certify the geometric model.

## Method

Per-rank least height by `Nat.find`; then the rank minimizing the potential of the representatives, then maximal rank among ties (`Finset.exists_min_image`, `exists_max_image`). Largestness: submodularity forces the join with `U` to be a minimizer, so `Submodule.eq_of_le_of_finrank_le` gives equality. Nesting: submodularity plus largestness applied to `U R W' ⊔ U R W`.
