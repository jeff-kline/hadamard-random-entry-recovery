# Round 1 report (tier L1)

Branch `lean`. Lean is not installed locally; every check below is a CI run of the `lean` workflow.

## Status per target

| # | Target | Declaration (Statements.lean) | Helper file | Status |
|---|--------|-------------------------------|-------------|--------|
| 1 | Prop 1.4 main inequality | `pigeonhole` | `L1/Pigeonhole.lean` (`card_small_le`, `pigeonhole_main`) | proved |
| 2 | Prop 1.4 (ii) | `pigeonhole_large_count` | `L1/Pigeonhole.lean` (`pigeonhole_large_count_aux`) | proved |
| 3 | Prop 1.4 (i) | `pigeonhole_small_count` | `L1/Pigeonhole.lean` (`Nscale_ge`, `Nscale_tendsto`, `pigeonhole_small_count_aux`) | proved |
| 4 | Lemma 5.1 | `dist_ge` | `L1/Distance.lean` (`col_orth`, `row_key`, `dist_ge_aux`) | proved |
| 5 | Prop 1.3 | `all_targets` | `L1/AllTargets.lean` (`agree_card`, `exists_pair`, `exists_perm`, `all_targets_aux`) | proved |
| 6 | Thm 1.1 given Thm 1.2 | `recovery_of_local` | `L1/Recovery.lean` (`desc_le`, `choose_bound`, `count_agree`, `recovery_aux`) | proved |

Not attempted (as instructed): `prediction_of_local`, `count_iff_predict`, `local_count` (still `sorry`).
The final CI run reports for the six proved declarations: `depends on axioms: [propext, Classical.choice, Quot.sound]` (no `sorryAx`). No `sorry`, `admit`, `native_decide` or `axiom` in any `L1/` file. No statement in `Statements.lean` and no definition in `Defs.lean` was changed; `Statements.lean` only gained four imports and the six proof bodies.

## CI runs

| Run id | Commit message (short) | Duration | Outcome |
|--------|------------------------|----------|---------|
| 50423667446 | first attempt (pigeonhole, distance, all targets) | 5m59s | infrastructure failure: `git` SSL timeout fetching `import-graph` during `lake exe cache get`; no Lean feedback |
| 50424611010 | add recovery_of_local | stuck in progress (GitHub-side hang after the job finished; cancel API returned 502) | build failed: 1 no-op `simp only at e` (AllTargets) and a parse error on `ᵀ` (Distance needs `open Matrix`). Errors read from the job-log API while the run was hung |
| 50426234916 | fix transpose notation | cancelled 8m (queued behind the hung run; superseded by the next push) | none |
| 50427120907 | robustify count_agree simp | 4m44s | failed: only Recovery errors (omega atoms `≠` vs `¬ =`; unannotated `mul_le_mul`); Pigeonhole, Distance, AllTargets compiled |
| 50427801206 | fix omega atoms and explicit types | 3m21s | success; axioms as above |

Runs consumed: 5 of 12 (counting the infrastructure failure and the cancelled run).

## Routes that differ from the paper

* Lemma 5.1 (`dist_ge`): no orthogonal-projector API. The paper's projector `P = n^{-1} Σ_{j∈R} h_j h_jᵀ` is replaced by two identities for `x = h_i - y_i` and `a_j = ⟨x, h_j⟩`: expansion `n x_c = Σ_j a_j h_{jc}` and Parseval `Σ_j a_j² = n ‖x‖²`, both from column orthogonality `HᵀH = nI` (obtained from `HHᵀ = nI` with `mul_eq_one_comm` for real matrices). Since `a_j = 0` for `j ∉ R` (rows equal), Cauchy–Schwarz over `R` gives `n x_c² ≤ r ‖x‖²`; for a differing cell `x_c² = 4` and `‖x‖² = 4 k_i`, so `n ≤ r k_i`. Summing over the `r` differing rows gives `n ≤ Σ k_i = d(H,Y)`. This is the paper's argument (`‖x‖∞ ≤ sqrt(r/n) ‖x‖₂`) written without projectors; I would call it the same route, but the author should confirm before it is described publicly.
* Prop 1.3 (`all_targets`): as in the paper, except that the two rows are chosen by an argmin/second-argmin argument (`exists_pair`: `n(r_i + r_j) ≤ 2|M|`) and the column permutation is built from `Finset.exists_equiv_extend_of_card_eq` applied to an embedding of the mask columns into the agreement set.
* Thm 1.1 (`recovery_of_local`): the paper's sum over `d` is realized by `Finset.sum_fiberwise_of_maps_to'` over `d ∈ [n, n²]`; the avoidance count `choose(n² - d, s) ≤ e^{-qd} choose(n², s)` is proved from an integer inequality `choose(A,s) N^s ≤ A^s choose(N,s)` (induction on `descFactorial`), then `1 - x ≤ e^{-x}`. The helper `recovery_aux` takes any `s` with `q n² ≤ s`; the statement is recovered with `s = ⌈q n²⌉₊`. `C ≥ 0` is derived from `LocalCountBound C` itself (taking `n = d = 2`), so `q ≥ 0` is a consequence, not an extra hypothesis. The hypothesis `q ≤ 1` is not used.

## Statements believed false or vacuous

None found. Observations (not defects):

* `pigeonhole` does not use `hF : F.Nonempty` (true for the empty family as well: both sides of the class-size sum vanish); the hypothesis is harmless.
* `recovery_of_local` does not use `hq1 : q ≤ 1`; for `q > 1` the binomial coefficient `choose(n², ⌈q n²⌉)` is zero and the statement holds trivially, consistent with the paper.
* `Real.log` of a natural number is natural log; `LocalCountBound` is stated for all `n ≥ 2` and `n ≤ d ≤ n²`, exactly as the paper's Theorem 1.2 range.

## Notes for the next round

* CI cost is dominated by the ~3.5 minute `lake exe cache get` / setup step; the build itself took about 1 minute. Job logs are readable through `gh api repos/<repo>/actions/jobs/<job id>/logs` even when the run object hangs.
* `push_neg` is deprecated in this Mathlib (warning only); `push Not` is the replacement.
