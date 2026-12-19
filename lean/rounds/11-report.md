# Round 11 (L3: E3 messages and decoding)

Status: E3a, E3b, the message definitions, E3c (decoding) and the first part of E3d (chain assembly, costs of M1 and M2) are DONE. Green runs: 50501761220 (E3a-c) and 50502931655 (E3d part, branch `lean`). CI runs used: 5 of 14 (50500991847 red: one `unfold condEnt` hit the sum, one `split_ifs` goal; 50501749199 cancelled by a follow-up push; 50501761220 green; 50502931655 green; plus the run for this report). All new main lemmas depend only on [propext, Classical.choice, Quot.sound] (audit lines added). No sorry/admit/native_decide/axiom in new files; pinned files untouched. `entropy_experiment`, `one_level`, `local_count` remain `sorry` (not attempted).

New files: `Level/EntropyFibre.lean`, `Level/Pivot.lean`, `Level/Messages.lean`, `Level/MessageChain.lean`.

## E3a: toolkit (`EntropyFibre.lean`, namespace `Entropy`, `Entropy.FinProb`)
- `condEnt_cond_le (f t g) : P.condEnt f (jnt t g) ≤ P.condEnt f t` (conditioning reduces entropy; needed to bound a message given the whole prefix by its entropy given the types, e.g. M7 via `ent_int_array_le`).
- `condEnt_le_log_fibre (f : Ω → β) (g : Ω → γ) (B : γ → Finset β) (hB : ∀ ω, f ω ∈ B (g ω)) : P.condEnt f g ≤ P.expect fun ω => Real.log (B (g ω)).card`.
- `pre t M k ω = (t ω, fun j => if j < k then some (M j ω) else none)` for `M : ℕ → Ω → δ` (the prefix `(t, M_<k)`), `pre_eq_iff`.
- `ent_pre_le t M r : P.ent (pre t M r) ≤ P.ent t + ∑ j ∈ range r, P.condEnt (M j) (pre t M j)`.
- `condEnt_le_sum_prefix t M r (h : ∀ ω ω', (∀ j, j < r → M j ω' = M j ω) → t ω' = t ω → Y ω' = Y ω) : P.condEnt Y t ≤ ∑ j ∈ range r, P.condEnt (M j) (pre t M j)`.
- `condEnt_le_sum_log ... (B : ℕ → γ × (ℕ → Option δ) → Finset δ) (hB : ∀ j ω, M j ω ∈ B j (pre t M j ω)) h : P.condEnt Y t ≤ ∑ j ∈ range r, P.expect fun ω => Real.log (B j (pre t M j ω)).card` (the multi-message form).
- `prob_T0 ν ω : (P0 ν).prob T0 (T0 ω) = ν.wt (T0 ω)` (the item left over from round 10; in `Messages.lean`). With `condEnt_of_fibre` this gives `H(Y | T) = 𝔼 log |τ.reps|` for one draw.

## E3b: pivot lemma over ℚ (`Pivot.lean`, namespace `Pivot`)
`phi U j` is the functional `v ↦ v j` on `U : Sub m`; `pspan U D j` the span of `phi U j'` over `j' < j`, `j' ∉ D`; `IsPivot U D j := j ∉ D ∧ phi U j ∉ pspan U D j`; `pivots U D`.
- `card_pivots_le U D : (pivots U D).card ≤ dim U` (linear independence of the pivot functionals via a maximal-index argument, then `Subspace.dual_finrank_eq`).
- `eval_zero_of_mem_pspan {w : U} (hz : ∀ j' < j, j' ∉ D → w.1 j' = 0) (h : phi U j ∈ pspan U D j) : w.1 j = 0` (the prefix form of E3b(2)).
- (3) "coordinates outside the support are never pivots" is not stated separately: for `U ≤ E_K` and `j ∉ K` the functional `phi U j` is `0`, so `0 ∈ pspan`, hence not a pivot. Not needed for decoding; needed only to bound pivots inside `K` if one wants a count smaller than `dim U` (the paper only uses `≤ dim U ≤ 4w`).
- `decode_vec U D guess hguess Y Y' (hU : toVec Y - toVec Y' ∈ U) (hpiv : ∀ j, IsPivot U D j → Y j - guess j Y = Y' j - guess j Y') : ∀ j, j ∉ D → Y j = Y' j`, where `hguess : ∀ j y y', (∀ j' < j, j' ∉ D → y j' = y' j') → guess j y = guess j y'`. This is exactly the paper's M7 recursion (nonpivot from the span, pivot from the correction), by strong induction on the index.

## Message definitions (`Messages.lean`)
All are functions of `ω : Fin c → Ω0 ν`, parametrized by `bad : TypeT → Finset (Fin m) → Prop`, `Iof : TypeT → Finset (Fin m) → Finset (Fin k)` (the witness `I`), `Uf : Sub m → Sub m` (`W ↦ U_{√R}(W)`, to be `L.U (√R)`), `D`, `ρ0`:
- M1 `Zfin ω`; M2 `msgSigns ω`, `msgFlags bad D ω`; M3 `msg3 D ω` (the set `E`); M4 `msg4` (`Y_i` if bad, else 0); M5 `msg5` (`(I_i, b_i)`, `b_i = ρ_i.part I_i`); M6 `msg6` (the coset `{v | toVec Y_i - v ∈ U'_i}`, `U'_i = Usp = Uf (V_{I_i,b_i} ⊓ E K)`); M7 `msg7` (`corr`: `Y_i(j) - Ŷ_i(j)` at pivots of `U'_i`, with `Ŷ_i(j) = guessF` using `qcond` from `chain_uniform`); M8 `msg8` (`Y_i` restricted to `D`).
- Deviation from the paper: M6 is the coset as a subset of `ℚ^m`, not an index into a list of projections; M7 is the sparse vector of corrections (length `m`, supported on pivots), not the compressed `⌊4w⌋`-slot array. Both are injective re-encodings of the paper's messages given earlier messages, so the cost bounds transfer (M6 via `classesMod`, M7 via a deterministic compression; see "Remaining").

## E3c: decoding (`Messages.lean`)
- `Kset_eq : Kset ν D ω = D ∪ suppV (Zfin ω) ∪ msg3 D ω` (K is a function of D, Z, E).
- `decode_index` (one index) and
  `decode_all : (∀ i, T0 (ω' i) = T0 (ω i)) → msgAll bad Iof Uf D ρ0 ω' = msgAll bad Iof Uf D ρ0 ω → ∀ i, Y0 (ω' i) = Y0 (ω i)`;
  `decode_determined` is the function form `(fun i => T0 (ω' i)) = ... → (fun i => Y0 (ω' i)) = ...`.
- **The decoding lemma holds for every choice of `bad`, `Iof`, `Uf`, `D`, `ρ0`.** It uses none of the properties (goodness, rank bounds, `K ⊇ supp Y_i`, normalisation) that the cost bounds use.

## E3d (part): chain assembly (`MessageChain.lean`)
- `Msg m k c` (sum of the eight message types), `Mseq … ω j` (index `0..7`, junk above), `tvec`, `Yvec`.
- `decode_chain : (∀ j < 8, Mseq … ω' j = Mseq … ω j) → tvec ω' = tvec ω → Yvec ω' = Yvec ω`.
- `condEnt_Y_le_chain : ((P0 ν).pi c).condEnt Yvec tvec ≤ ∑ j ∈ range 8, ((P0 ν).pi c).condEnt (fun ω => Mseq … ω j) (pre tvec (fun j ω => Mseq … ω j) j)`.
- `cost1 : (j = 0 term) ≤ Real.log ((reps Zs (k*c) u).image Rep.val).card` (via `Zfin_mem`; for `Zs = Zset P S C` this is `log |𝒴_{kc}| = k c u · H_{kc}`).
- `cost2 : (j = 1 term) ≤ 2 * c * Real.log 2`.

## Mismatch search: paper decoding argument versus Lean
The decoding argument is correct as written; the formalization found no gap. Points checked and what Lean needs:
1. **`K` recoverable.** The paper's `K = D ∪ supp Z ∪ E` needs `supp Z ⊆ ⋃ supp Y_h` (true, as `Z = ∑ ±Y_h`); formalised as `Kset_eq`, `exists_of_Zfin_ne`.
2. **Goodness is irrelevant to decoding.** The decoder never needs `Y_i ∈ E_K` or the rank bound; `Y_i ∈ y_i^0 + U'_i` is replaced by "the coset message equals", so `Y - Y' ∈ U'_i` follows from equality of the coset messages alone. (`Y_i ∈ E_K` is needed only for the M6 *count*, to see that the coset is one of the classes of members of `F_{I,b}` supported in `K`.)
3. **Pivot order and `D`.** The paper lists coordinates `j ∉ D` in increasing order; pivots are defined against earlier coordinates outside `D` only (`pspan`), and `guess` may depend only on those (`qcond` depends on `y` only through `S = univ \ D`, `qcond_congr`). This is what `decode_vec` needs and it matches `chain_uniform`'s `qcond F S j` with `S = univ \ D`. There is no circularity: a pivot's correction uses `Ŷ(j)`, which reads `Z(j)`, `τ_i` and earlier outside-`D` values; the nonpivot rule reads earlier outside-`D` values only.
4. **Where the cost proofs will need extra care (not decoding):**
   - M6 must range over members of `F_{I,b}` supported in `K` and `Y_i - y` lies in `V_{I,b} ⊓ E_K` for two such members; `quot_count` is stated for `classesMod F (U R S)` with `S ⊇` all pairwise differences, so one takes `S = V ⊓ E K`, `R := √R_paper`. The set of values has `‖y‖² ≤ w`, so `r² = w` and `1 ≤ r² ≤ m` hold (`w = ku ≤ m`, `a ≥ a₀`). The Lean `msg6` coset equals one `mkQ`-class; `card (image coset) = classesMod` needs the (easy) injection between the two images.
   - M8: members with the same outside-`D` values differ by `V ⊓ E_D`; `dim U_R(V ⊓ E_D) ≤ dim U_R(V ⊓ E_J) ≤ d₀` needs `U_mono` and `E_D ≤ E_{J_i}` (`D ⊆ J_i`, `Jset` defn) and `TypeT.Good` at `ρ_i`, where Lean's `Good` quantifies `∀ ρ ∈ τ.reps` with `ρ.part I`, matching `b_i`. `fibres` then gives the factor `(2√w+1)^{d₀}`. One point to watch: the entries of `Y_i` restricted to `D` are bounded by `√w` (from `normSq Y ≤ w`), not by `w`; `fibres` takes a box bound `b`, so use `b = ⌊√w⌋`.
   - M5 for the bad indices is the default `(∅, 0)`; the cost `k log 2 + ℓ¹ count` is per good index and the number of good indices is `≤ c`; the paper's `‖b_i‖₁ ≤ 2βw` uses `|I| ≤ 2βk` and `‖z_ℓ‖₁ ≤ u`, giving `‖b_i‖₁ ≤ 2βk u = 2βw`; Lean's `Good` has `|I| ≤ 2βk` with real `β`, so `‖b‖₁ ≤ |I| · u`.
   - M7: cost uses `condEnt_cond_le` to drop the prefix and `ent_int_array_le` on the compressed array `X`. The compressed array (pivots listed in increasing order, `⌊4w⌋` slots) is a function of `(msg7, pivot set)`, and `msg7` determines it. Since the pivot set is a function of earlier messages, the chain step bound is `H(msg7 | prefix) ≤ H(X)` where `X` is an injective re-encoding of `msg7` given `Usp`; this should go through `condEnt_le_of_determined` with the pivot set in the conditioning. Pivot count `≤ dim U'_i ≤ 2(w + d₀) ≤ 4w` via `card_pivots_le` and `rank_coord_ext` (needs `J_i ⊆ K`, `|K \ J_i| ≤ w`, both in place).
   - The paper's M3 bound `𝔼|E| ≤ ∑_{j ∉ D} c² p_j²` needs "two distinct draws nonzero at `j`" and independence of two coordinates of the product law; `expect_pi_indep` handles one factor against the rest, so apply it twice (or a pairwise version). Not yet done.

## Remaining (L3)
E3d: costs of M3 (`ent_subset_le` with the `c²p_j²` union bound), M4 (`log_card_l1_le`, `expect_bad_le`), M5, M6 (`quot_count` at `√R`, `rank_coord_ext`), M7 (E4's `E‖X‖₁` bound), M8 (`quot_count` at `R`, `U_mono`, `fibres`); each is a `condEnt_le_log_fibre` instance with the ℕ-chain `B j` from `Mseq`, except M7 which uses `condEnt_cond_le` + `ent_int_array_le`. Then E4 (corrections), E5 (algebra to `entropy_experiment`), E6 (`one_level`). `entropy_experiment`, `one_level`, `local_count` unchanged (sorry).
