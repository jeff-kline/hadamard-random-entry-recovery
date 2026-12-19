# Round 12 (L3 E3d: per-message costs M3-M6, M8)

Status: costs of M3, M4, M5, M6, M8 DONE and green (run 50512666510, branch `lean`). M7 NOT attempted. CI runs used: 4 of 14 (50509095303 red: missing import of EntropyBounds; 50510330625 red: `l1_le_normSq` after push_cast; 50511414807 red: two coercion/rewrite errors in M6; 50512666510 green), plus one for this report. All new main lemmas: axioms [propext, Classical.choice, Quot.sound] (audit lines added). New files contain no sorry/admit/native_decide/axiom. `entropy_experiment`, `one_level`, `local_count` unchanged (sorry).

New files: `Level/CostCommon.lean`, `CostM3.lean`, `CostM4.lean` (M4, M5), `CostM6.lean`, `CostM8.lean` (also `decode_outside_chain`).

## Tools
- `condEnt_le_log_inv f g B hB hinv : H(f|g) <= E log |B|` for a bound set `B ω` constant on fibres of `g` (used with `g = pre ...`; avoids extracting data from the Option-prefix).
- `condEnt_le_ent`, `expect_mono`, `expect_mul_const`, `expect_coord`, `expect_pair` (two coordinates of the product law), `log_card_piFinset`, `mseq_Z/signs/flags/3..7`, `kset_of_prefix`, `pre_unpack`.
- `decode_outside_chain`: types + M1..M7 determine every `Y_i` outside `D` (decoding without the M8 step; copy of the `decode_index` argument).

## Statements proved (paper vs Lean)
Notation: w = k u, s = w. In every message-cost lemma the bad predicate is `bad = not G` (`hbad`), generic `Iof`, `Uf`, `D`; the paper's fixed choices are instantiated by hypotheses (below).

| Msg | Lean bound (exact) | Paper | Comparison |
|---|---|---|---|
| M3 `cost3` | `H <= s log(e m / s)` for any `s >= c^2 θ w`, `0<s<=m/2`, where `p_j <= θ` for `j∉D`; `expect_card_msg3_le : E|E| <= Σ_{j∉D} c^2 p_j^2` | `E|E| <= Σ c^2 p_j^2 <= c w e^{-a/4}`, `H <= s̄ log(e m/s̄)` | same; with `θ = e^{-a/4}/c`, `s = c w e^{-a/4}`. The final inequality `<= c w a e^{-a/4}` (uses `cw >= (e/2) m e^{-a/2}`) is E5 algebra, not done |
| M4 `cost4` | `<= β c · w log(3 e m / w)` | `β c w log(4em/w)` | stronger constant (3e vs 4e) via `log_card_l1_explicit`; needs `0<w<=m`; `‖Y‖₁ <= ‖Y‖² <= w` proved (`l1_le_normSq`) |
| M5 `cost5` | `<= c (k log 2 + s5 log(3em/s5))`, `s5 = 2βku` | `k log 2 + 2βw log(2ema^3/w)` per index | same shape (3e/2 vs 2e); extra hypotheses `hZ: ∀ z∈Zs, ‖z‖₁ <= u` and `hI: good ⇒ |I| <= 2βk`, `0<s5<=m` |
| M6 `cost6` | `<= c · c1 (w/Rq²) log(3 m Rq²/w)`, with `Uf = L.U Rq`, `Rq>=1`, `1<=w<=m` | `c1 (w/R) log(3mR/w)`, `Uf = U_{√R}` | identical with `Rq=√R` (`Rq²=R`); `card_cosetsK_le` via `quot_count` and the injection of coset images into `classesMod` |
| M8 `cost8` | `<= c (c1 (w/Rp²) log(3 m Rp²/w) + d0 log(3√m))` | `c1 (w/R²) log(3mR²/w) + d0 log(3√m)` | the paper writes the scale-R count with `R²`; Lean's `quot_count` at scale `Rp` gives `Rp²`, so with `Rp = R_paper` the Lean bound has `Rp²` in the same place. Extra hypotheses: `hdim` (Good ⇒ `dim U_Rp(V_{I,b} ⊓ E_{J_i}) <= d0`, `D ⊆ J_i` proved internally), `0<=d0`, `1<=w<=m` |

Vacuity check: none of the bounds is vacuous or weaker than the paper's; no bound needed a hypothesis not already implicit in the paper (`w<=m`, `‖z‖₁<=u` for summands of `𝒵(𝒞)`, `|I|<=2βk` from goodness). Findings:
1. `msg8` is defined for all `i`; for bad `i` it is a function of M4, so cost 0 (`S8` uses the singleton `rD D (msg4 i)`). Harmless deviation from "entries of good Y_i".
2. M8 needs `Y_i` outside `D` from the prefix `M1..M7`: this is an extra decoding lemma (`decode_outside_chain`), implicit in the paper.
3. `Iof` is not required to be lexicographically first; any witness works because `I` is transmitted. The cost lemma only needs `hI`.
4. M4/M5/M6/M8 fibres are products over `i` of per-index sets selected by the M2 flags; `E[#bad] <= β c` (`expect_bad_le`) is used only in M4; M5/M6/M8 use the cruder `#good <= c`, as in the paper's "per index" costs.
5. `hZ` (summands of `Zs` have `ℓ¹ <= u`) holds for `Zset P S C` (entries in `{0,±1}`, support `<= idist <= u`) but is NOT yet proved; it is a hypothesis of `cost5`.

## Fixed parameters (not yet bundled)
The lemmas take `bad = ¬G`, `Iof`, `Uf`, `D`, `ρ0` abstractly. Instantiation still to write (small): `G := TypeT.Good L R β d0`; `Iof τ J := Classical.epsilon (fun I => |I|<=2βk ∧ ∀ρ∈τ.reps, dim U_R(V_{I,ρ.part I} ⊓ E_J) <= d0)` (spec by `epsilon_spec` from `Good`); `Uf := L.U (√R)` (`Rq=√R`, `Rq²=R` by `Real.sq_sqrt`); `D := Dset ν (e^{-a/4}/c)` (`hperm` from `card_Jset_permitted`, `hθ`/`hD` from `Dset` definition, `θ = e^{-a/4}/c`); `ρ0 = e^{-a/8}`. No choice left implicit beyond `Iof` being any witness.

## Remaining (L3)
- M7: `H(M7 | prefix) <= H(X)`, needs the compressed array (pivots in increasing order, `⌊4w⌋` slots), `card_pivots_le`, `rank_coord_ext` (`dim U'_i <= 2(w+d0) <= 4w`; `J_i ⊆ K`, `|K\J_i|<=w` already in place), E4 (`E‖X‖₁` bound, tower/chain rule) and `ent_int_array_le`.
- Instantiation of fixed parameters above; `hZ` for `Zset`.
- E5 (algebra to `entropy_experiment`), E6 (`one_level`).
