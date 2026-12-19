import Mathlib
import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.Sparse.Chernoff

/-!
# The sampled decoding rule and its error count (Proposition 5.2)

For a Hadamard matrix `X`, a row index `i`, and a reference vector `r` agreeing with `X i` except
in at most `T` places, the rule of the paper (average `b_J X_{J c}` over `s` sampled rows `J`,
round to the nearer of `0` and `-r_c`) recovers `X i c` for all but a small fraction of the
sampled sequences.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

/-- The real sign of a Boolean entry. -/
def sv (b : Bool) : ℝ := (sgn b : ℝ)

lemma sv_sq (b : Bool) : sv b ^ 2 = 1 := by cases b <;> norm_num [sv, sgn]
lemma sv_abs (b : Bool) : |sv b| = 1 := by cases b <;> norm_num [sv, sgn]
lemma sv_not (b : Bool) : sv (!b) = - sv b := by cases b <;> norm_num [sv, sgn]
lemma sv_diff_sq (a b : Bool) : ((sv a - sv b) / 2) ^ 2 = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [sv, sgn]
lemma sv_diff_abs (a b : Bool) : |(sv a - sv b) / 2| = if a ≠ b then 1 else 0 := by
  cases a <;> cases b <;> norm_num [sv, sgn]

/-- Row and column orthogonality of a sign matrix. -/
structure Orth {n : ℕ} (X : SignMatrix n) : Prop where
  row : ∀ i j, ∑ k, sv (X i k) * sv (X j k) = if i = j then (n : ℝ) else 0
  col : ∀ i j, ∑ k, sv (X k i) * sv (X k j) = if i = j then (n : ℝ) else 0

lemma Orth.of_had {n : ℕ} {X : SignMatrix n} (h : IsHadamard X) : Orth X :=
  ⟨fun i j => L1.row_orth h i j, fun i j => L1.col_orth h i j⟩

lemma Orth.transpose {n : ℕ} {X : SignMatrix n} (h : Orth X) : Orth (fun a b => X b a) :=
  ⟨h.col, h.row⟩

lemma gram_lin {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ a b, ∑ j, W j a * W j b = if a = b then (n : ℝ) else 0) (x : Fin n → ℝ)
    (c : Fin n) :
    ∑ j, (∑ a, W j a * x a) * W j c = n * x c := by
  calc ∑ j, (∑ a, W j a * x a) * W j c
      = ∑ j, ∑ a, x a * (W j a * W j c) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        ring
    _ = ∑ a, ∑ j, x a * (W j a * W j c) := Finset.sum_comm
    _ = ∑ a, x a * (if a = c then (n : ℝ) else 0) := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [← Finset.mul_sum, hW a c]
    _ = n * x c := by
        rw [Finset.sum_eq_single c]
        · rw [if_pos rfl, mul_comm]
        · intro b _ hb
          rw [if_neg hb, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ c) h

lemma gram_sq {n : ℕ} (W : Fin n → Fin n → ℝ)
    (hW : ∀ a b, ∑ j, W j a * W j b = if a = b then (n : ℝ) else 0) (x : Fin n → ℝ) :
    ∑ j, (∑ a, W j a * x a) ^ 2 = n * ∑ a, x a ^ 2 := by
  have h1 : ∀ j, (∑ a, W j a * x a) ^ 2
      = ∑ b, x b * ((∑ a, W j a * x a) * W j b) := by
    intro j
    rw [sq, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun b _ => by ring)
  calc ∑ j, (∑ a, W j a * x a) ^ 2
      = ∑ j, ∑ b, x b * ((∑ a, W j a * x a) * W j b) :=
        Finset.sum_congr rfl (fun j _ => h1 j)
    _ = ∑ b, ∑ j, x b * ((∑ a, W j a * x a) * W j b) := Finset.sum_comm
    _ = ∑ b, x b * (n * x b) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [← Finset.mul_sum, gram_lin W hW x b]
    _ = n * ∑ a, x a ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun b _ => by ring)

/-- The entrywise change `(X i a - r a) / 2`. -/
def xv {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) (a : Fin n) : ℝ :=
  (sv (X i a) - sv (r a)) / 2

/-- The inner product `b_j = ⟨x_j, x⟩`. -/
def bq {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) (j : Fin n) : ℝ :=
  ∑ a, sv (X j a) * xv X i r a

/-- The sampled variable `b_j X_{jc}`. -/
def ff {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) (c j : Fin n) : ℝ :=
  bq X i r j * sv (X j c)

/-- The computable `b_k` of the decoder, from the sampled rows `rows k`. -/
def bb {n s : ℕ} (J : Fin s → Fin n) (i : Fin n) (rows : Fin s → Fin n → Bool)
    (r : Fin n → Bool) (k : Fin s) : ℝ :=
  ((if J k = i then (n : ℝ) else 0) - ∑ c, sv (rows k c) * sv (r c)) / 2

/-- The averaged estimate of the change at `c`. -/
def avgEst {n s : ℕ} (J : Fin s → Fin n) (i : Fin n) (rows : Fin s → Fin n → Bool)
    (r : Fin n → Bool) (c : Fin n) : ℝ :=
  (1 / (s : ℝ)) * ∑ k, bb J i rows r k * sv (rows k c)

/-- The decoding rule: flip `r c` when the estimate rounds to `-r c`. -/
def guess {n s : ℕ} (J : Fin s → Fin n) (i : Fin n) (rows : Fin s → Fin n → Bool)
    (r : Fin n → Bool) (c : Fin n) : Bool :=
  if (1 / 2 : ℝ) < (-sv (r c)) * avgEst J i rows r c then !(r c) else r c

lemma err_abs (p q : Bool) (a : ℝ)
    (h : (if (1 / 2 : ℝ) < (-sv p) * a then !p else p) ≠ q) :
    1 / 2 ≤ |a - (sv q - sv p) / 2| := by
  by_cases hc : (1 / 2 : ℝ) < (-sv p) * a
  · rw [if_pos hc] at h
    have hq : q = p := by revert h; cases p <;> cases q <;> simp
    have h1 : |(-sv p) * a| = |a| := by rw [abs_mul, abs_neg, sv_abs, one_mul]
    have h2 : (-sv p) * a ≤ |(-sv p) * a| := le_abs_self _
    rw [hq, sub_self, zero_div, sub_zero]
    linarith
  · rw [if_neg hc] at h
    have hq : q = !p := by revert h; cases p <;> cases q <;> simp
    rw [hq, sv_not]
    have h1 : sv p * (a + sv p) = sv p * a + 1 := by
      have := sv_sq p
      nlinarith [this]
    have h2 : |sv p * (a + sv p)| = |a + sv p| := by rw [abs_mul, sv_abs, one_mul]
    have h3 : sv p * (a + sv p) ≤ |sv p * (a + sv p)| := le_abs_self _
    have h4 : a - (-sv p - sv p) / 2 = a + sv p := by ring
    rw [h4]
    push_neg at hc
    linarith [h1, h2, h3, hc]

lemma bb_eq {n s : ℕ} {X : SignMatrix n} (hX : Orth X) (J : Fin s → Fin n) (i : Fin n)
    (r : Fin n → Bool) (k : Fin s) :
    bb J i (fun k => X (J k)) r k = bq X i r (J k) := by
  have h := hX.row (J k) i
  unfold bb bq xv
  have h2 : ∑ a, sv (X (J k) a) * ((sv (X i a) - sv (r a)) / 2)
      = ((∑ a, sv (X (J k) a) * sv (X i a)) - ∑ a, sv (X (J k) a) * sv (r a)) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl (fun a _ => by ring)
  rw [h2, h]

lemma ff_sum {n : ℕ} {X : SignMatrix n} (hX : Orth X) (i : Fin n) (r : Fin n → Bool)
    (c : Fin n) : ∑ j, ff X i r c j = n * xv X i r c :=
  gram_lin (fun j a => sv (X j a)) hX.col (xv X i r) c

lemma xv_sq_sum {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) :
    ∑ a, xv X i r a ^ 2 = ((univ.filter fun a => X i a ≠ r a).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl (fun a _ => sv_diff_sq (X i a) (r a))

lemma xv_abs_sum {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) :
    ∑ a, |xv X i r a| = ((univ.filter fun a => X i a ≠ r a).card : ℝ) := by
  rw [Finset.natCast_card_filter]
  exact Finset.sum_congr rfl (fun a _ => sv_diff_abs (X i a) (r a))

lemma ff_sq_sum {n : ℕ} {X : SignMatrix n} (hX : Orth X) (i : Fin n) (r : Fin n → Bool)
    (c : Fin n) :
    ∑ j, ff X i r c j ^ 2 = n * ((univ.filter fun a => X i a ≠ r a).card : ℝ) := by
  have h1 : ∀ j, ff X i r c j ^ 2 = (∑ a, sv (X j a) * xv X i r a) ^ 2 := by
    intro j
    unfold ff bq
    rw [mul_pow, sv_sq, mul_one]
  rw [Finset.sum_congr rfl (fun j _ => h1 j)]
  rw [gram_sq (fun j a => sv (X j a)) hX.col (xv X i r), xv_sq_sum]

lemma bq_abs_le {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) (j : Fin n) :
    |bq X i r j| ≤ ((univ.filter fun a => X i a ≠ r a).card : ℝ) := by
  unfold bq
  calc |∑ a, sv (X j a) * xv X i r a| ≤ ∑ a, |sv (X j a) * xv X i r a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, |xv X i r a| := by
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [abs_mul, sv_abs, one_mul]
    _ = _ := xv_abs_sum X i r

lemma xv_abs_le {n : ℕ} (X : SignMatrix n) (i : Fin n) (r : Fin n → Bool) (c : Fin n) :
    |xv X i r c| ≤ 1 := by
  unfold xv
  rw [sv_diff_abs]
  split_ifs <;> norm_num

/-- **Error count of the sampled rule.** -/
lemma guess_err_count {n : ℕ} (hn : 0 < n) {X : SignMatrix n} (hX : Orth X) (s : ℕ)
    (hs : 0 < s) (i : Fin n) (r : Fin n → Bool) (T : ℕ) (hT : 1 ≤ T)
    (hdiff : (univ.filter fun c => X i c ≠ r c).card ≤ T) (c : Fin n) :
    ((univ.filter fun J : Fin s → Fin n =>
        guess J i (fun k => X (J k)) r c ≠ X i c).card : ℝ)
      ≤ 2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T)))) := by
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hdR : (((univ.filter fun a => X i a ≠ r a).card : ℕ) : ℝ) ≤ T := by exact_mod_cast hdiff
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hs0 : (s : ℝ) ≠ 0 := hsR.ne'
  have hT0 : (T : ℝ) ≠ 0 := hTpos.ne'
  have hlam : (0 : ℝ) ≤ 1 / (4 * T) := by positivity
  have hmean : ∑ j, (ff X i r c j - xv X i r c) = 0 := by
    rw [Finset.sum_sub_distrib, ff_sum hX]
    simp
  have hff : ∀ j, |ff X i r c j| ≤ T := by
    intro j
    unfold ff
    rw [abs_mul, sv_abs, mul_one]
    exact (bq_abs_le X i r j).trans hdR
  have hbd : ∀ j, 1 / (4 * (T : ℝ)) * |ff X i r c j - xv X i r c| ≤ 1 := by
    intro j
    have h1 : |ff X i r c j - xv X i r c| ≤ 2 * T := by
      calc |ff X i r c j - xv X i r c| ≤ |ff X i r c j| + |xv X i r c| := abs_sub _ _
        _ ≤ T + 1 := add_le_add (hff j) (xv_abs_le X i r c)
        _ ≤ 2 * T := by linarith
    calc 1 / (4 * (T : ℝ)) * |ff X i r c j - xv X i r c|
        ≤ 1 / (4 * (T : ℝ)) * (2 * T) := mul_le_mul_of_nonneg_left h1 hlam
      _ = 1 / 2 := by first | (field_simp; done) | (field_simp; ring)
      _ ≤ 1 := by norm_num
  have hvar : ∑ j, (ff X i r c j - xv X i r c) ^ 2 ≤ n * (T : ℝ) := by
    have h1 : ∑ j, (ff X i r c j - xv X i r c) ^ 2
        = ∑ j, ff X i r c j ^ 2 + (n * xv X i r c ^ 2 - 2 * xv X i r c * (n * xv X i r c)) := by
      calc ∑ j, (ff X i r c j - xv X i r c) ^ 2
          = ∑ j, (ff X i r c j ^ 2 + (xv X i r c ^ 2 - 2 * xv X i r c * ff X i r c j)) :=
            Finset.sum_congr rfl (fun j _ => by ring)
        _ = ∑ j, ff X i r c j ^ 2 + ∑ j, (xv X i r c ^ 2 - 2 * xv X i r c * ff X i r c j) :=
            Finset.sum_add_distrib
        _ = _ := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ff_sum hX]
            simp
    rw [h1, ff_sq_sum hX]
    have h2 : (0 : ℝ) ≤ n * xv X i r c ^ 2 := by positivity
    have h3 : (n : ℝ) * ((univ.filter fun a => X i a ≠ r a).card : ℝ) ≤ n * T :=
      mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg n)
    nlinarith [h2, h3]
  have hch := chernoff_abs s (ff X i r c) (xv X i r c) (1 / (4 * (T : ℝ))) (T : ℝ) (1 / 2) hlam
    hmean hbd hvar
  have hexp : -(1 / (4 * (T : ℝ)) * s * (1 / 2)) + s * ((1 / (4 * (T : ℝ))) ^ 2 * T)
      = -((s : ℝ) / (16 * T)) := by
    first | (field_simp; done) | (field_simp; ring)
  rw [hexp] at hch
  refine le_trans ?_ hch
  have hsub : (univ.filter fun J : Fin s → Fin n =>
        guess J i (fun k => X (J k)) r c ≠ X i c) ⊆
      (univ.filter fun J : Fin s → Fin n =>
        (s : ℝ) * (1 / 2) ≤ |∑ k, (ff X i r c (J k) - xv X i r c)|) := by
    intro J hJ
    rw [Finset.mem_filter] at hJ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hJ2 := hJ.2
    have habs := err_abs (r c) (X i c)
      (avgEst J i (fun k => X (J k)) r c) hJ2
    have havg : avgEst J i (fun k => X (J k)) r c = (1 / (s : ℝ)) * ∑ k, ff X i r c (J k) := by
      unfold avgEst ff
      congr 1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [bb_eq hX]
    have hsum : ∑ k, (ff X i r c (J k) - xv X i r c)
        = (s : ℝ) * (avgEst J i (fun k => X (J k)) r c - xv X i r c) := by
      rw [havg, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      first | (field_simp; done) | (field_simp; ring)
    rw [hsum, abs_mul, abs_of_pos hsR]
    have hx : (sv (X i c) - sv (r c)) / 2 = xv X i r c := rfl
    rw [hx] at habs
    exact mul_le_mul_of_nonneg_left habs hsR.le
  exact Nat.cast_le.mpr (Finset.card_le_card hsub)

end Sparse
end LocalCount
