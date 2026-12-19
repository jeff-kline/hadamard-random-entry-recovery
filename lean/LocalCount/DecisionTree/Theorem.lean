import LocalCount.DecisionTree.Defs
import LocalCount.DecisionTree.Distance
import LocalCount.DecisionTree.Count
import LocalCount.DecisionTree.Identify

/-!
# Lemma 7.4 and Corollary 7.5 (decision trees), pinned statements

Notation as in the paper: `m` variables, depth `t`, truth tables of length `2^m`, and
`μ(F, g) = hammingDist F g / 2^m`. Corollary 7.5 is unconditional: it uses Theorem 1.9
(`LocalCount.Adaptive.adaptive_identification`), which is proved. Its constant `K` is existential
here; in the paper it is the constant of Theorem 1.9 (enlarged to `1` if necessary).
-/

open Finset

noncomputable section

namespace LocalCount.DecisionTree

/-- **Lemma 7.4, first claim.** Distinct members of `DT_t(m)` satisfy `μ ≥ 2^{-t}`, i.e. they differ
in at least `2^m / 2^t` points. -/
theorem dt_dist {m t : ℕ} {f g : (Fin m → Bool) → Bool} (hf : f ∈ DT m t) (hg : g ∈ DT m t)
    (hfg : f ≠ g) : 2 ^ m ≤ 2 ^ t * hammingDist f g := by
  exact dt_dist_aux hf hg hfg

/-- **Lemma 7.4, second claim.** For `m ≥ 1`, every `F` and every `k ≥ 0`, at most `(2(6m)^t)^k`
functions `g ∈ DT_t(m)` satisfy `μ(F, g) < (k+1) 2^{-t-1}`. -/
theorem dt_count {m : ℕ} (hm : 1 ≤ m) (t k : ℕ) (F : (Fin m → Bool) → Bool) :
    (((DT m t).filter (fun g => (hammingDist F g : ℝ) < (k + 1) * 2 ^ m / 2 ^ (t + 1))).card : ℝ)
      ≤ (2 * (6 * (m : ℝ)) ^ t) ^ k := by
  exact dt_count_aux hm t k F

/-- **Corollary 7.5.** There is a constant `K ≥ 1` such that for `m, t ≥ 1` a deterministic adaptive
strategy identifies every `f ∈ DT_t(m)` from at most `min{2^m, 2^{t+1} K (t log(6m) + log 4)}`
membership queries, in at most `(t+2)²` rounds. -/
theorem dt_identification :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ m t : ℕ, 1 ≤ m → 1 ≤ t →
      ∃ S : Adaptive.Strategy (Fin m → Bool), ∀ f ∈ DT m t, S.result f = f ∧
        (S.cost f : ℝ) ≤ min ((2 : ℝ) ^ m)
          ((2 : ℝ) ^ (t + 1) * K * (t * Real.log (6 * m) + Real.log 4)) ∧
        S.rounds f ≤ (t + 2) ^ 2 := by
  exact dt_identification_aux

end LocalCount.DecisionTree
