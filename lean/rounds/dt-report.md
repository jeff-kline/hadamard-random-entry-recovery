# Decision trees (Lemma 7.4, Corollary 7.5): report

Status: DONE. Green run 50500214900 (branch `lean-dt`); `#print axioms` for `dt_dist`, `dt_count`, `dt_identification` shows only [propext, Classical.choice, Quot.sound]. Closure of `LocalCount.DecisionTree.Theorem` (scripts/closure.sh) has no sorry/admit/native_decide/axiom. CI runs used: 4 (50497711533 red, 50498500510 red, 50500214900 green; plus the statements run 50495585153 green).

Pinned files: `Defs.lean` untouched. `Theorem.lean`: statements unchanged; added three imports and replaced the three `sorry` bodies by `exact dt_dist_aux hf hg hfg`, `exact dt_count_aux hm t k F`, `exact dt_identification_aux`. No compile fix was needed. Other edits: `LocalCountAudit.lean` (3 print-axioms lines).

New files (`lean/LocalCount/DecisionTree/`):
- `Distance.lean`: `dt_dist_aux {t} {f g} (hf : f ∈ DT m t) (hg : g ∈ DT m t) (hfg : f ≠ g) : 2 ^ m ≤ 2 ^ t * hammingDist f g`. No F2 polynomials: `E m t h` = XOR of indicators of subcubes cut by at most `t` constraints; trees of depth t lie in `E` (`E_tree`); Reed-Muller induction on |V| (`E_weight`) using `wt_split : 2 * wt h = wt (h ∘ x_i:=0) + wt (h ∘ x_i:=1)` and `E_der` (the XOR of the two restrictions has degree t-1).
- `Count.lean`: `count_nat (hm : 1 ≤ m) : ∀ t F k, (N m t F k).card ≤ (2 * (6 * m) ^ t) ^ k` in ℕ (`N` = filter with `2^(t+1) * d < (k+1) * 2^m`), then `dt_count_aux` (the pinned real form). Handles the variable-elimination issue by keeping restrictions `g ∘ update · i b` as functions on the full cube (`DTree.sub`, `DT_split`, `ham_split : 2 d(F,g) = d(F0,g0) + d(F1,g1)`); the induction is on t only, with A_t fixed in terms of the original m. Coarser than the paper: pair count bounded by (k+1)^2 and each term by A_{t-1}^k; `key_arith : 2 + m(k+1)^2 ≤ (6m)^k` (k,m ≥ 1).
- `Identify.lean`: `dt_identification_aux` (the pinned statement). K = max K0 1 with K0 from `Adaptive.adaptive_identification`; case K p ≥ 1 uses one full query (`fullStrategy`, 1 round, cost 2^m); otherwise p < 1, Δ = max 1 (2^m / 2^t), `sum_bound` (fibres by k = ⌊2^{t+1}d/2^m⌋, k ∈ [2, 2^{t+1}], term ≤ exp(-L)^k, count ≤ A_t^k, geometric sum ≤ 1/2), rounds via Nat.log ≤ t.

Deviations / observations: none false or vacuous. dt_dist holds for all m (m = 0 included), as the fidelity audit noted. Theorem 1.9's instance is used with ι = Fin m → Bool, X = DT m t exactly as stated.
