# Round 9 (L3: E0, E0', E1): Lemma 2.9, Lemma 2.10, finite entropy toolkit

Status: DONE for E0, E0' and E1. Green run 50492213926 (branch `lean`): build, strict Theorem 1.9 step, axiom print all succeeded. CI runs used: 5 of 14 (50489036917 green E0/E0'; 50489857786, 50490617712, 50491455385 red, fixing only Entropy/EntropyBounds/EntropyChain compile errors; 50492213926 green), plus the run for this report.

All new proofs depend only on [propext, Classical.choice, Quot.sound] (see the axiom print for each name). No new file contains sorry/admit/native_decide/axiom. Pinned files untouched; `Level/Statements.lean` changed only by two imports and the bodies of `rank_coord_ext` and `anchors_fixed_law`.

## E0. `rank_coord_ext` (Lemma 2.9), proved (`Level/Proofs/Rank.lean`)

Pinned statement unchanged:
`theorem rank_coord_ext {m} {R : ℝ} (hR : 1 < R) (V : Sub m) {J K : Finset (Fin m)} (hJK : J ⊆ K) {w d₀ : ℕ} (hw : (K \ J).card ≤ w) (hd : dim (L.U R (V ⊓ E J)) ≤ d₀) : dim (L.U (Real.sqrt R) (V ⊓ E K)) ≤ 2 * (w + d₀)`.
Proof = plan steps 1-6; step 5 is `dim_le_dim_inf_E_add : A ≤ E K → dim A ≤ dim (A ⊓ E J) + (K \ J).card` (rank-nullity for the coordinate map on `A`). Fields used: ldet_bot, ldet_nonneg, ldet_coord, Phi_le, U_le, pot_U. Helper lemmas: `mem_E_iff`, `dim_mono`, `dim_le_card_of_le_E : A ≤ E J → dim A ≤ J.card`.
Observation: `hJK : J ⊆ K` is not used (the statement is true without it).

## E0'. `anchors_fixed_law` (Lemma 2.10), proved (`Level/Proofs/Anchors.lean`)

Pinned statement unchanged. The `round` recursion is handled with a potential
`Q_J(S) = (10/log m) Φ_R(W_S ⊓ E_J) − dim U_R(W_S ⊓ E_J)/⌊m^{1/10}⌋`:
`Q_step` (adding a row never decreases `Q_J`, and raises it by at least 1 when the row is not R-cheap on `W_S ⊓ E_J`), `Q_le_zero`, `Q_ge` (range `[−|J|·B, 0]`, `B = 10 log R/log m + 1/⌊m^{1/10}⌋`), then induction over the iterates of `roundStep`:
`ε · |S_n \ S₀| ≤ Σ_J μ(J) (Q_J(S_n) − Q_J(S₀))`. Final bound `anchors_aux` does not use `hRm : R ≤ 2 log²(3m)` or `ε < 1`; only `2 ≤ m`, `2 ≤ R` (used as `1 ≤ R`), `0 < ε`. No change to the statement was needed.

## E1. Finite entropy toolkit

Files `Level/Entropy.lean`, `Level/EntropyBounds.lean`, `Level/EntropyChain.lean`, `Level/EntropyProduct.lean`, all in namespace `LocalCount.Level.Entropy`, imported from `LocalCount.lean`. They do not import the lattice interface.

Setting: `structure FinProb (Ω) [Fintype Ω]` with `p : Ω → ℝ`, `nonneg`, `sum_one`. For `f : Ω → β` (any type; classical decidability): `P.prob f b = ℙ(f = b)`, `P.expect g = Σ p ω g ω`, `P.ent f = P.expect (fun ω => -Real.log (P.prob f (f ω)))` (= −Σ_b ℙ(f=b) log ℙ(f=b); `ent_eq_sum_negMulLog`), `jnt f g = fun ω => (f ω, g ω)`, `P.condEnt f g = P.ent (jnt f g) - P.ent g`.

Main statements (all `P : FinProb Ω`):
- `gibbs (f) (q : β → ℝ) (B : Finset β) (hB : ∀ ω, f ω ∈ B) (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b ∈ B, q b ≤ 1) (hpos : ∀ ω, 0 < P.p ω → 0 < q (f ω)) : P.ent f ≤ P.expect fun ω => -Real.log (q (f ω))`.
- `ent_nonneg : 0 ≤ P.ent f`; `ent_le_log (hB : ∀ ω, f ω ∈ B) (hne : B.Nonempty) : P.ent f ≤ Real.log B.card`.
- `ent_le_of_determined (h : ∀ ω ω', f ω' = f ω → g ω' = g ω) : P.ent g ≤ P.ent f` (data processing); `ent_comp_le`, `ent_le_jnt_left/right`, `ent_jnt_comm`, `ent_jnt_comp`, `ent_le_of_comp`.
- `ent_jnt_le : P.ent (jnt f g) ≤ P.ent f + P.ent g` (subadditivity).
- `ent_jnt_add_le (t f g) : P.ent (jnt t (jnt f g)) + P.ent t ≤ P.ent (jnt t f) + P.ent (jnt t g)` (strong subadditivity).
- `condEnt_jnt_le : P.condEnt (jnt f g) t ≤ P.condEnt f t + P.condEnt g t`; `condEnt_nonneg`.
- `condEnt_le_of_determined (h : ∀ ω ω', M ω' = M ω → t ω' = t ω → Y ω' = Y ω) : P.condEnt Y t ≤ P.condEnt M t` (decoding inequality for one message; for several messages apply it with `M = jnt M₁ M₂`, plus `condEnt_jnt_le`, iteratively).
- `ent_int_array_le (X : Ω → Fin N → ℤ) (lam > 0) : P.ent X ≤ lam * P.expect (fun ω => (l1 (X ω) : ℝ)) + N * Real.log ((1 + exp (-lam)) / (1 - exp (-lam)))`, `l1 x = Σ |x i|`.
- `log_card_l1_le (A : Finset (Fin N → ℤ)) (s) (hA : ∀ x ∈ A, (l1 x : ℝ) ≤ s) (hne) (lam > 0) : log A.card ≤ lam * s + N * log((1+e^{-lam})/(1-e^{-lam}))` and `log_card_l1_explicit (hs0 : 0 < s) (hsN : s ≤ N) : log A.card ≤ s * log (3 * exp 1 * N / s)` (ℓ¹ count for (M4), (M5); constant 3e rather than the paper's 4e).
- `ent_subset_le (E : Ω → Finset (Fin m)) (s) (hs0 : 0 < s) (hsm : s ≤ m/2) (hE : P.expect (fun ω => ((E ω).card : ℝ)) ≤ s) : P.ent E ≤ s * log (exp 1 * m / s)` (for (M3)).
- Chain rule: `pref Y d S j` keeps coordinates `k ∈ S`, `k < j` of `Y : Ω → Fin n → β` and sets the others to `d`. `chain_rule : ∑ j ∈ S, P.condEnt (fun ω => Y ω j) (pref Y d S j) ≤ P.ent Y`. `hb q = negMulLog q + negMulLog (1-q)` (binary entropy; `hb_nonneg`, `hb_ge_log : 0 ≤ q ≤ ρ ≤ 1, 0 < ρ → q * log (1/ρ) ≤ hb q`). `condEnt_bool (B : Ω → Bool) (Z) : P.ent (jnt Z B) - P.ent Z = P.expect (fun ω => hb (P.prob (jnt Z B) (Z ω, true) / P.prob Z (Z ω)))`. `chain_binary (R : β → Bool) : ∑ j ∈ S, P.expect (fun ω => hb (ℙ(R(Y_j)=true | pref_j) at ω)) ≤ P.ent Y`, with the conditional probability written as a ratio of `prob`s, i.e. `q_j`. For uniform `Y` on a finite set, `prob` is a ratio of cardinalities, so this is the counting form of the paper's chain rule; E4 still has to instantiate it (uniform `FinProb` on a Finset, `ent = log |F|` via `ent_le_log`/equality, `R = (· ≠ 0)`).
- Products: `FinProb.pi P₀ c : FinProb (Fin c → Ω₀)` (weights `∏ P₀.p (ω i)`), `expect_pi_indep (hG : ∀ ω a, G (Function.update ω i a) = G ω) : (P₀.pi c).expect (fun ω => F (ω i) * G ω) = P₀.expect F * (P₀.pi c).expect G`.

Not in E1 (left for E2-E4): an `ent` of a uniform law equal to `log |F|` as an equality (only `≤` via `ent_le_log` is proved; equality needs a short lemma), the multi-message decoding lemma for 8 messages in one statement, and the tower property / Cauchy-Schwarz steps of E4.

## Deviations from the plan

- The plan's `H(f | g)` is `condEnt f g = ent (jnt f g) - ent g` as planned; the conditional-subadditivity and decoding lemmas are stated for this definition (pair order `(f, g)`), with strong subadditivity in the `(t, ·)` pair order for convenience.
- ℓ¹ count has constant 3e instead of 4e (stronger).
- E1 contains no Jensen-based route; everything goes through `gibbs`.

## Anything false or vacuous?

No pinned statement looks unprovable or vacuous from the fields as stated. `ldet_coord` (det Λ(V ∩ E_J) ≤ det Λ(V) for every rational V and J) is the single non-interface lattice input of Lemma 2.9; its proof in the paper (coordinate projection, integrality, `‖p‖ ≤ 1`) works for every V, so the field is not stronger than the paper's argument. `rank_coord_ext` does not need `J ⊆ K`; `anchors_fixed_law` does not need `R ≤ 2 log²(3m)` or `ε < 1`.

## Remaining (L3)

E2 (the experiment setup), E3 (messages and decoding; the entropy tools above are meant for (M1)-(M8)), E4 (corrections), E5, E6 (`one_level`), unchanged `entropy_experiment`, `one_level`, `local_count` sorryAx.
