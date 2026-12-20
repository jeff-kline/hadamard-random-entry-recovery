import LocalCount.Level.Defs

/-!
# The experiment of Lemma 3.2: greedy signs, concatenated representations (plan item E2)

Pure facts about integer vectors and representations, independent of the probability space:

* `card_supp_le_normSq` : `|suppV y| ≤ ‖y‖²` for integer vectors;
* `gsum` : the greedy signed sums `∑ τ_h Y_h` with `⟨τ_n Y_n, ∑_{h<n} τ_h Y_h⟩ ≤ 0`,
  `normSq_gsum_le` : `‖∑ τ_h Y_h‖² ≤ ∑ ‖Y_h‖²`;
* `concatRep` : concatenation of `c` representations of length `k` (with signs) into one of length
  `k * c`; `concat_mem_reps`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment

variable {m : ℕ}

/-- Dot product of integer vectors. -/
def dotp (x y : IVec m) : ℤ := ∑ j, x j * y j

/-- Support of an integer vector. -/
def suppV (y : IVec m) : Finset (Fin m) := Finset.univ.filter fun j => y j ≠ 0

lemma card_supp_le_normSq (y : IVec m) : ((suppV y).card : ℤ) ≤ normSq y := by
  unfold suppV normSq
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases hj : y j = 0
  · simp [hj]
  · have h1 : (1 : ℤ) ≤ |y j| := Int.one_le_abs hj
    have h2 : |y j| ^ 2 = y j ^ 2 := sq_abs (y j)
    rw [if_pos hj, Nat.cast_one]
    nlinarith

lemma sg_mul_self (b : Bool) : sg b * sg b = 1 := by
  cases b <;> simp [sg]

/-- Squared norm after adding a signed vector with non-positive correlation. -/
lemma normSq_add_sg (s y : IVec m) (b : Bool) (hb : sg b * dotp y s ≤ 0) :
    normSq (s + sg b • y) ≤ normSq s + normSq y := by
  have hs := sg_mul_self b
  have e : ∀ j, (s + sg b • y) j ^ 2 = s j ^ 2 + 2 * sg b * (y j * s j) + y j ^ 2 := by
    intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y j ^ 2) * hs
  have key : normSq (s + sg b • y) = normSq s + 2 * (sg b * dotp y s) + normSq y := by
    unfold normSq dotp
    calc ∑ j, (s + sg b • y) j ^ 2
        = ∑ j, (s j ^ 2 + 2 * sg b * (y j * s j) + y j ^ 2) := Finset.sum_congr rfl fun j _ => e j
      _ = ∑ j, s j ^ 2 + (2 * sg b) * ∑ j, (y j * s j) + ∑ j, y j ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = ∑ j, s j ^ 2 + 2 * (sg b * ∑ j, y j * s j) + ∑ j, y j ^ 2 := by ring
  rw [key]
  linarith

/-- The greedy signed partial sums: `gsum Y n = ∑_{h<n} τ_h Y_h`, where `τ_h = +1` iff
`⟨Y_h, gsum Y h⟩ ≤ 0`. -/
def gsum (Y : ℕ → IVec m) : ℕ → IVec m
  | 0 => 0
  | n + 1 => gsum Y n + sg (decide (dotp (Y n) (gsum Y n) ≤ 0)) • Y n

/-- The greedy sign (`true` is `+1`). -/
def gb (Y : ℕ → IVec m) (n : ℕ) : Bool := decide (dotp (Y n) (gsum Y n) ≤ 0)

lemma gsum_succ (Y : ℕ → IVec m) (n : ℕ) : gsum Y (n + 1) = gsum Y n + sg (gb Y n) • Y n := rfl

lemma gsum_eq (Y : ℕ → IVec m) (n : ℕ) :
    gsum Y n = ∑ h ∈ Finset.range n, sg (gb Y h) • Y h := by
  induction n with
  | zero => simp [gsum]
  | succ n ih => rw [gsum_succ, ih, Finset.sum_range_succ]

lemma gb_sign (Y : ℕ → IVec m) (n : ℕ) : sg (gb Y n) * dotp (Y n) (gsum Y n) ≤ 0 := by
  by_cases h : dotp (Y n) (gsum Y n) ≤ 0
  · have e : gb Y n = true := by simp [gb, h]
    have hs : sg true = 1 := by simp [sg]
    rw [e, hs]
    linarith
  · have e : gb Y n = false := by simp [gb, h]
    have hs : sg false = -1 := by simp [sg]
    have h' : 0 < dotp (Y n) (gsum Y n) := by omega
    rw [e, hs]
    linarith

lemma normSq_gsum_le (Y : ℕ → IVec m) (n : ℕ) :
    normSq (gsum Y n) ≤ ∑ h ∈ Finset.range n, normSq (Y h) := by
  induction n with
  | zero => simp [gsum, normSq]
  | succ n ih =>
    have h1 := normSq_add_sg (gsum Y n) (Y n) (gb Y n) (gb_sign Y n)
    rw [gsum_succ, Finset.sum_range_succ]
    linarith

lemma normSq_gsum_le_mul (Y : ℕ → IVec m) (n : ℕ) (B : ℤ) (hY : ∀ h, normSq (Y h) ≤ B) :
    normSq (gsum Y n) ≤ n * B := by
  refine le_trans (normSq_gsum_le Y n) ?_
  calc ∑ h ∈ Finset.range n, normSq (Y h) ≤ ∑ h ∈ Finset.range n, B :=
        Finset.sum_le_sum fun h _ => hY h
    _ = n * B := by simp

/-! ## Concatenation of representations -/

/-- Flip a Boolean when the sign `e` is negative. -/
def fl (e b : Bool) : Bool := if e then b else !b

lemma sg_fl (e b : Bool) : sg (fl e b) = sg e * sg b := by
  cases e <;> cases b <;> simp [fl, sg]

/-- The concatenation of the representations `ρ i`, each with overall sign `ε i`. The index
`(ℓ, i) ∈ Fin k × Fin c` is identified with `Fin (k * c)`. -/
def concatRep {k c : ℕ} (ε : Fin c → Bool) (ρ : Fin c → Rep m k) : Rep m (k * c) where
  σ l := fl (ε ((finProdFinEquiv (m := k) (n := c)).symm l).2)
    ((ρ ((finProdFinEquiv (m := k) (n := c)).symm l).2).σ
      ((finProdFinEquiv (m := k) (n := c)).symm l).1)
  z l := (ρ ((finProdFinEquiv (m := k) (n := c)).symm l).2).z
    ((finProdFinEquiv (m := k) (n := c)).symm l).1

lemma concatRep_val {k c : ℕ} (ε : Fin c → Bool) (ρ : Fin c → Rep m k) :
    (concatRep ε ρ).val = ∑ i, sg (ε i) • (ρ i).val := by
  unfold Rep.val
  have e1 : ∑ l : Fin (k * c), sg ((concatRep ε ρ).σ l) • (concatRep ε ρ).z l
      = ∑ p : Fin k × Fin c, sg ((concatRep ε ρ).σ (finProdFinEquiv p)) •
          (concatRep ε ρ).z (finProdFinEquiv p) :=
    (Equiv.sum_comp (finProdFinEquiv (m := k) (n := c))
      (fun l => sg ((concatRep ε ρ).σ l) • (concatRep ε ρ).z l)).symm
  rw [e1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [concatRep, Equiv.symm_apply_apply, sg_fl, mul_smul]

lemma mem_reps_prop {Zs : Finset (IVec m)} {k u : ℕ} {ρ : Rep m k} (h : ρ ∈ reps Zs k u) :
    normSq ρ.val ≤ (k : ℤ) * u ∧ ∀ ℓ, ρ.z ℓ ∈ Zs := by
  unfold reps at h
  rw [Finset.mem_filter] at h
  refine ⟨h.2, ?_⟩
  obtain ⟨⟨p1, p2⟩, hp, hpρ⟩ := Finset.mem_image.mp h.1
  rw [← hpρ]
  intro ℓ
  exact Fintype.mem_piFinset.mp (Finset.mem_product.mp hp).2 ℓ

lemma mem_reps_of {Zs : Finset (IVec m)} {k u : ℕ} (ρ : Rep m k) (hz : ∀ ℓ, ρ.z ℓ ∈ Zs)
    (hn : normSq ρ.val ≤ (k : ℤ) * u) : ρ ∈ reps Zs k u := by
  unfold reps
  rw [Finset.mem_filter]
  refine ⟨?_, hn⟩
  rw [Finset.mem_image]
  refine ⟨(ρ.σ, ρ.z), ?_, rfl⟩
  rw [Finset.mem_product]
  exact ⟨Fintype.mem_piFinset.mpr (fun _ => Finset.mem_univ _), Fintype.mem_piFinset.mpr hz⟩

/-- A signed concatenation of admissible representations of length `k`, with small total norm, is an
admissible representation of length `k * c`. -/
lemma concat_mem_reps {Zs : Finset (IVec m)} {k c u : ℕ} (ε : Fin c → Bool) (ρ : Fin c → Rep m k)
    (hz : ∀ i ℓ, (ρ i).z ℓ ∈ Zs)
    (hn : normSq (∑ i, sg (ε i) • (ρ i).val) ≤ ((k * c : ℕ) : ℤ) * u) :
    concatRep ε ρ ∈ reps Zs (k * c) u := by
  refine mem_reps_of _ ?_ ?_
  · intro l
    exact hz _ _
  · rw [concatRep_val]
    exact hn

end Experiment
end LocalCount.Level
