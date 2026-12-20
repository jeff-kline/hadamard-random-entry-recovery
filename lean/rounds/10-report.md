# Round 10 (L3: E1 gaps, E2 experiment setup)

Status: DONE for E1 gaps and E2. Green run 50496958699 (branch `lean`). CI runs used: 3 of 14 (50495096449 red: wrong import `TypeDist` lives in `Level/Statements`, two decidability/beta fixes; 50496029058 red: two `split_ifs` on beta-redexes; 50496958699 green), plus the run for this report. All new lemmas depend only on [propext, Classical.choice, Quot.sound] (audit lines added). No sorry/admit/native_decide/axiom in new files; pinned files untouched. `Experiment*.lean` import `Level/Statements` (for `TypeDist`), which still contains the `entropy_experiment`/`one_level` sorries upstream, not in the new files.

New files: `Level/EntropyUniform.lean`, `Level/ExperimentGreedy.lean`, `Level/Experiment.lean`, `Level/ExperimentZ.lean` (namespaces `LocalCount.Level.Entropy` and `LocalCount.Level.Experiment`).

## E1 gaps (EntropyUniform.lean)
- (a) `FinProb.ent_of_injective (hf : Injective f) : P.ent f = P.expect fun ω => -log (P.p ω)`; `ent_uniform_of_injective (hn : 0<n) (hcard : Fintype.card Ω = n) (hp : ∀ ω, P.p ω = 1/n) (hf) : P.ent f = log n`. For H(Y|T)=𝔼 log|F_T| use
  `FinProb.condEnt_of_fibre (hinj : ∀ ω ω', f ω = f ω' → T ω = T ω' → ω = ω') (N : γ → ℕ) (hN : ∀ ω, P.p ω * N (T ω) = P.prob T (T ω)) : P.condEnt f T = P.expect fun ω => log (N (T ω))`. (In Ω0 with p = ν(τ)/|reps τ|, `prob T (T ω) = ν(τ)` is still to be shown: it follows from `expect_P0`-style sigma sums; not done.)
- (b) `FinProb.condEnt_pi_le (t) (r) (M : Fin r → Ω → δ) : P.condEnt (fun ω j => M j ω) t ≤ ∑ j, P.condEnt (M j) t`;
  `FinProb.condEnt_le_sum_of_determined (h : ∀ ω ω', (∀ j, M j ω' = M j ω) → t ω' = t ω → Y ω' = Y ω) : P.condEnt Y t ≤ ∑ j, P.condEnt (M j) t`. Deviation: "everywhere", not "on the support" (the experiment's messages are defined for all ω, so this suffices). Messages share one type δ; for 8 heterogeneous messages use `condEnt_jnt_le` repeatedly or a sum type.
- (c) `unif F hF : FinProb ↥F` (uniform), `unif_prob`, `expect_unif`, `qcond F S j y` (ratio of two counts: members of F agreeing with y on earlier coordinates of S, resp. also nonzero at j),
  `chain_uniform (F : Finset (Fin n → ℤ)) (hF : F.Nonempty) (S) : ∑ j ∈ S, (∑ y ∈ F, hb (qcond F S j y)) / F.card ≤ log F.card`.
  E4 must apply it per type (F = values of τ) and average over τ with `expect_P0`; the conditioning on T is by this per-fibre application.

## E2 (Experiment.lean, ExperimentZ.lean, ExperimentGreedy.lean)
Definitions:
- `Ω0 ν = Σ τ : ↥ν.supp, ↥(τ.1.reps)` (draws of a type and a representation of it); `T0 ω = ω.1.1`, `R0 ω = ω.2.1`, `Y0 ω = (R0 ω).val`; `P0 ν : FinProb (Ω0 ν)` with weight `ν.wt τ / |τ.reps|`; experiment space `Fin c → Ω0 ν` with law `(P0 ν).pi c`.
- `expect_P0 ν f : (P0 ν).expect (fun ω => f (T0 ω)) = ∑ τ ∈ ν.supp, ν.wt τ * f τ`.
- `pj ν j = (P0 ν).expect (if Y0 ω j ≠ 0 then 1 else 0)`; `Dset ν θ = {j | θ < pj ν j}`; `Jset ν D i ω = D ∪ ⋃_{h≠i} suppV (Y0 (ω h))`; `Kset ν D ω = D ∪ ⋃_h suppV (Y0 (ω h))`; `yseq ω n` (Y_n, 0 beyond c); `Zfin ω = gsum (yseq ω) c` (greedy signs: τ_n = +1 iff ⟨Y_n, partial sum⟩ ≤ 0).
Lemmas (k u : ℕ, w = (k:ℝ)*u, θ = exp(-(a/4))/c):
- `sum_pj_le ν : ∑ j, pj ν j ≤ k*u`.
- `card_Dset_le ν (hc : 0 < c) a : (Dset ν (exp (-(a/4))/c)).card ≤ c*(k*u)*exp(a/4)`.
- `card_Jset_permitted ν (hc : 0<c) a (ha : 0 ≤ a) i ω : (Jset ν (Dset ν θ) i ω).card ≤ 3*c*(k*u)*exp(a/4)` (matches the pinned permitted bound; needs a ≥ 0 only).
- `Jset_update ν D i ω x : Jset ν D i (Function.update ω i x) = Jset ν D i ω` (feeds `expect_pi_indep`).
- `Jset_subset_Kset`; `card_Kset_sdiff_le : ((Kset ν D ω \ Jset ν D i ω).card : ℝ) ≤ k*u`.
- `normSq_Zfin_le ω : normSq (Zfin ω) ≤ c*(k*u)` (also `normSq_Zfin_le_sum` ≤ ∑ normSq (Y_h)); greedy inequality proved by induction (`normSq_gsum_le`).
- `Zfin_mem ω : Zfin ω ∈ (reps Zs (k*c) u).image Rep.val` — and `Ysums P S C (k*c)` is by definition this image for `Zs = Zset P S C`. Concatenation `concatRep` uses `finProdFinEquiv : Fin k × Fin c ≃ Fin (k*c)`; `concatRep_val`, `concat_mem_reps`.
- `expect_bad_le ν D G perm β (hperm : ∀ i ω, perm (Jset ν D i ω)) (hν : ∀ J, perm J → (∑ τ ∈ ν.supp, if G τ J then 0 else ν.wt τ) ≤ β) : ((P0 ν).pi c).expect (fun ω => ∑ i, if G (T0 (ω i)) (Jset ν D i ω) then 0 else 1) ≤ β * c`. Instantiate `G τ J := τ.Good L R β d₀ J` and `perm J := J.card ≤ 3*c*w*exp(a/4)`; the hypothesis `hν` is syntactically the pinned `entropy_experiment` hypothesis.

## Mismatches and notes for E3-E5
- No mismatch found between the paper's objects and `TypeT`/`Good`/`Hk`: a type is a set of representations with injective value map, so "uniform on F" is realised as uniform on `τ.reps`, with `Y = ρ.val` (injective on `reps`). `Good` quantifies over `ρ ∈ τ.reps` and uses `ρ.part I`, matching b_I. `Hk` uses `Ysums` = image of `reps` under `Rep.val` with the norm filter `normSq ≤ k*u`, matching 𝒴_k.
- `D` has `θ` free; the E3 messages must treat `D` as determined by `ν` (it is: `Dset ν θ` depends only on `ν`).
- Not done in E2: the paper's `p_j` for each i is the same marginal (true by symmetry of the product; E4 uses the per-i marginal inside `Ω0` directly, so no lemma is needed). `suppV` is the support of the *value*; `|supp Y| ≤ ‖Y‖² ≤ w` is `card_supp_Y0_le`.
- Lemma 3.2 needs `c ≥ 1`; `c = ⌊e^{a/2}⌋ ≥ 2` for a ≥ 2·log 2 (a₀ ≥ 2 suffices); `a ≥ 0` for permitted.

## Remaining (L3)
E3 (messages M1-M8 and the decoding/injectivity), E4 (corrections: apply `chain_uniform` per type, tower property, Cauchy-Schwarz, second kind error by independence, `ent_int_array_le`), E5 (conclusion), E6 (`one_level`); `entropy_experiment`, `one_level`, `local_count` unchanged (sorry).
