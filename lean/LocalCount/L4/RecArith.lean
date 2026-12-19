import Mathlib

/-!
# Arithmetic of the dense recursion (plan D3)

`Fa a m = ∑_{i < ⌈m/2⌉} a i`; the recursion step from width `m` to `l = ⌈m/2⌉` pays for the two
distance terms by `Fa a m - Fa a l` and `Fa b m - Fa b l`.
-/

open Finset

noncomputable section

namespace LocalCount.L4

/-- `F_a(m) = ∑_{i < ⌈m/2⌉} a_i`. -/
def Fa (a : ℕ → ℕ) (m : ℕ) : ℝ := ∑ i ∈ range ((m + 1) / 2), (a i : ℝ)

lemma Fa_nonneg (a : ℕ → ℕ) (m : ℕ) : 0 ≤ Fa a m :=
  Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma Fa_diff (a : ℕ → ℕ) (ha : Antitone a) (m l : ℕ) (hl : l = (m + 1) / 2) :
    ((l / 2 : ℕ) : ℝ) * (a l : ℝ) ≤ Fa a m - Fa a l := by
  unfold Fa
  rw [← hl]
  have hk : (l + 1) / 2 ≤ l := by omega
  have h1 : ∑ i ∈ range ((l + 1) / 2), (a i : ℝ) + ∑ i ∈ Finset.Ico ((l + 1) / 2) l, (a i : ℝ) =
      ∑ i ∈ range l, (a i : ℝ) := Finset.sum_range_add_sum_Ico (fun i => (a i : ℝ)) hk
  have h2 : (Finset.Ico ((l + 1) / 2) l).card • (a l : ℝ) ≤
      ∑ i ∈ Finset.Ico ((l + 1) / 2) l, (a i : ℝ) :=
    Finset.card_nsmul_le_sum _ _ _ (fun i hi => by
      have : i ≤ l := (Finset.mem_Ico.mp hi).2.le
      exact_mod_cast ha this)
  rw [Nat.card_Ico, nsmul_eq_mul] at h2
  have h3 : l - (l + 1) / 2 = l / 2 := by omega
  rw [h3] at h2
  linarith

lemma log_quarter {n m l : ℕ} (hn : 1 ≤ n) (hl2 : 2 ≤ l) (hml : m ≤ 2 * l) (hlm : l ≤ m)
    (hnm : n < m * m) :
    Real.log n ≤ 4 * Real.log l ∧ Real.log n ≤ 4 * Real.log m := by
  have h1 : m * m ≤ 4 * (l * l) := by nlinarith [Nat.mul_le_mul hml hml]
  have h2 : 4 ≤ l * l := by nlinarith
  have h3 : 4 * (l * l) ≤ l * l * (l * l) := Nat.mul_le_mul_right _ h2
  have h4 : n ≤ l ^ 4 := by
    calc n ≤ m * m := hnm.le
      _ ≤ 4 * (l * l) := h1
      _ ≤ l * l * (l * l) := h3
      _ = l ^ 4 := by ring
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlR : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have h5 : Real.log n ≤ Real.log ((l : ℝ) ^ 4) :=
    Real.log_le_log hnR (by exact_mod_cast h4)
  rw [Real.log_pow] at h5
  push_cast at h5
  have h6 : Real.log l ≤ Real.log m := Real.log_le_log hlR (by exact_mod_cast hlm)
  constructor
  · exact h5
  · linarith

lemma dist_term {x y M A D : ℝ} (hx : 0 < x) (hy : x / 4 ≤ y) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hMA : M * A ≤ 6 * D) : M * A / y ≤ 24 * D / x := by
  have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy
  rw [div_le_iff₀ hy0]
  have h0 : 0 ≤ 24 * D / x := div_nonneg (mul_nonneg (by norm_num) hD) hx.le
  have h1 : 24 * D / x * (x / 4) ≤ 24 * D / x * y := mul_le_mul_of_nonneg_left hy h0
  have h2 : 24 * D / x * (x / 4) = 6 * D := by
    first
      | (field_simp; ring)
      | field_simp
  linarith

lemma pow_shrink {m l : ℕ} (hm : 3 ≤ m) (hl : l = (m + 1) / 2) :
    7 * (l : ℝ) ^ ((39 : ℝ) / 20) ≤ 5 * (m : ℝ) ^ ((39 : ℝ) / 20) := by
  have h3 : 3 * l ≤ 2 * m := by omega
  have hmR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hlR : (l : ℝ) ≤ 2 / 3 * m := by
    have : (3 : ℝ) * l ≤ 2 * m := by exact_mod_cast h3
    linarith
  have h1 : (l : ℝ) ^ ((39 : ℝ) / 20) ≤ (2 / 3 * (m : ℝ)) ^ ((39 : ℝ) / 20) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hlR (by norm_num)
  rw [Real.mul_rpow (show (0 : ℝ) ≤ 2 / 3 by norm_num) hmR.le] at h1
  have h2 : ((2 : ℝ) / 3) ^ ((39 : ℝ) / 20) ≤ 2 / 3 := by
    have e : ((2 : ℝ) / 3) ^ ((39 : ℝ) / 20) = (2 / 3) * ((2 : ℝ) / 3) ^ ((19 : ℝ) / 20) := by
      rw [show ((39 : ℝ) / 20) = 1 + 19 / 20 by norm_num,
        Real.rpow_add (show (0 : ℝ) < 2 / 3 by norm_num), Real.rpow_one]
    have h4 : ((2 : ℝ) / 3) ^ ((19 : ℝ) / 20) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    rw [e]
    nlinarith
  have hm0 : 0 ≤ (m : ℝ) ^ ((39 : ℝ) / 20) := Real.rpow_nonneg hmR.le _
  nlinarith [mul_le_mul_of_nonneg_right h2 hm0]

lemma rec_arith {B : ℝ} (hB : 1 ≤ B) {n m l : ℕ} (a b : ℕ → ℕ) (ha : Antitone a)
    (hb : Antitone b) (hn : 2 ≤ n) (hm3 : 3 ≤ m) (hnm : n < m * m) (hl : l = (m + 1) / 2)
    (K : ℝ) :
    B * ((m : ℝ) * a l / Real.log m + (m : ℝ) ^ ((39 : ℝ) / 20)) +
      B * ((l : ℝ) * b l / Real.log l + (l : ℝ) ^ ((39 : ℝ) / 20)) +
      (24 * B * (Fa a l + Fa b l) / Real.log n + 6 * B * (l : ℝ) ^ ((39 : ℝ) / 20) + K) ≤
    24 * B * (Fa a m + Fa b m) / Real.log n + 6 * B * (m : ℝ) ^ ((39 : ℝ) / 20) + K := by
  have hl2 : 2 ≤ l := by omega
  have hml : m ≤ 2 * l := by omega
  have hlm : l ≤ m := by omega
  have hB0 : 0 ≤ B := by linarith
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨hq1, hq2⟩ := log_quarter (by omega) hl2 hml hlm hnm
  have hy1 : Real.log n / 4 ≤ Real.log m := by linarith
  have hy2 : Real.log n / 4 ≤ Real.log l := by linarith
  have hDa := Fa_diff a ha m l hl
  have hDb := Fa_diff b hb m l hl
  have hm6 : m ≤ 6 * (l / 2) := by omega
  have hl6 : l ≤ 6 * (l / 2) := by omega
  have hm6R : (m : ℝ) ≤ 6 * ((l / 2 : ℕ) : ℝ) := by exact_mod_cast hm6
  have hl6R : (l : ℝ) ≤ 6 * ((l / 2 : ℕ) : ℝ) := by exact_mod_cast hl6
  have haL : (0 : ℝ) ≤ (a l : ℝ) := Nat.cast_nonneg _
  have hbL : (0 : ℝ) ≤ (b l : ℝ) := Nat.cast_nonneg _
  have hh0 : (0 : ℝ) ≤ ((l / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hMA1 : (m : ℝ) * a l ≤ 6 * (Fa a m - Fa a l) := by
    calc (m : ℝ) * a l ≤ (6 * ((l / 2 : ℕ) : ℝ)) * a l :=
          mul_le_mul_of_nonneg_right hm6R haL
      _ = 6 * (((l / 2 : ℕ) : ℝ) * a l) := by ring
      _ ≤ 6 * (Fa a m - Fa a l) := by linarith
  have hMA2 : (l : ℝ) * b l ≤ 6 * (Fa b m - Fa b l) := by
    calc (l : ℝ) * b l ≤ (6 * ((l / 2 : ℕ) : ℝ)) * b l :=
          mul_le_mul_of_nonneg_right hl6R hbL
      _ = 6 * (((l / 2 : ℕ) : ℝ) * b l) := by ring
      _ ≤ 6 * (Fa b m - Fa b l) := by linarith
  have hDa0 : 0 ≤ Fa a m - Fa a l := le_trans (mul_nonneg hh0 haL) hDa
  have hDb0 : 0 ≤ Fa b m - Fa b l := le_trans (mul_nonneg hh0 hbL) hDb
  have t1 := dist_term hx hy1 haL hDa0 hMA1
  have t2 := dist_term hx hy2 hbL hDb0 hMA2
  have t1' := mul_le_mul_of_nonneg_left t1 hB0
  have t2' := mul_le_mul_of_nonneg_left t2 hB0
  have hp := pow_shrink hm3 hl
  have hp' := mul_le_mul_of_nonneg_left hp hB0
  have E : 24 * B * (Fa a m + Fa b m) / Real.log n =
      24 * B * (Fa a l + Fa b l) / Real.log n + B * (24 * (Fa a m - Fa a l) / Real.log n) +
        B * (24 * (Fa b m - Fa b l) / Real.log n) := by
    ring
  rw [E]
  nlinarith
end LocalCount.L4
