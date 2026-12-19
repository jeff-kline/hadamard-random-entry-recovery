import Mathlib

/-!
# Scalar schedule lemmas (plan §4, §5)

* `half_le_floor`, `a_step`: the recursion `k ↦ k ⌊e^{a/2}⌋` changes `a` by `a/2 ≤ · ≤ 3a/4`.
* `sum_rpow_neg_le`: geometric sums `∑ a_i^{-p} ≤ T^{-p}/(1-(3/4)^p)` for a decaying sequence.
* `chain_H`, `prod_one_add_le_two`: the reverse product recursion `H₁ ≤ 2 H_s + 2X`.
* `tele_sum`: `∑ (1+j) 2^{-j} ≤ 4`.
-/

open Finset

noncomputable section

namespace LocalCount.L4

lemma half_le_floor {y : ℝ} (hy : 1 ≤ y) : y / 2 ≤ (⌊y⌋₊ : ℝ) := by
  have h1 : (1 : ℝ) ≤ (⌊y⌋₊ : ℝ) := by
    have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
    exact_mod_cast this
  have h2 := Nat.lt_floor_add_one y
  by_cases hy2 : y < 2
  · linarith
  · push_neg at hy2
    linarith

lemma a_step {a : ℝ} (ha : 4 ≤ a) {c : ℕ} (hc : c = ⌊Real.exp (a / 2)⌋₊) :
    1 ≤ c ∧ a / 2 ≤ a - Real.log c ∧ a - Real.log c ≤ 3 * a / 4 ∧
      a - Real.log c ≤ a - 1 := by
  have hexp1 : (1 : ℝ) ≤ Real.exp (a / 2) := Real.one_le_exp (by linarith)
  have hcge : Real.exp (a / 2) / 2 ≤ (c : ℝ) := by
    rw [hc]
    exact half_le_floor hexp1
  have hcle : (c : ℝ) ≤ Real.exp (a / 2) := by
    rw [hc]
    exact Nat.floor_le (Real.exp_pos _).le
  have hc1 : 1 ≤ c := by
    rw [hc]
    exact Nat.le_floor (by exact_mod_cast hexp1)
  have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hlog_le : Real.log c ≤ a / 2 := by
    have := Real.log_le_log hcpos hcle
    rwa [Real.log_exp] at this
  have hlog_ge : a / 2 - Real.log 2 ≤ Real.log c := by
    have h := Real.log_le_log (by positivity) hcge
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h
    exact h
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  refine ⟨hc1, by linarith, by linarith, by linarith⟩

lemma geom_sum_mul' {r : ℝ} (n : ℕ) : (∑ j ∈ range n, r ^ j) * (1 - r) = 1 - r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
    ring

lemma geom_sum_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 1 / (1 - r) := by
  have h := geom_sum_mul' (r := r) n
  have hpos : 0 < 1 - r := by linarith
  have h0 : 0 ≤ r ^ n := pow_nonneg hr0 n
  first
    | (rw [le_div_iff₀ hpos, h]; linarith)
    | (rw [le_div_iff hpos, h]; linarith)

lemma rpow_neg_le' {p : ℝ} (hp : 0 < p) {a b : ℝ} (hb : 0 < b) (h : b ≤ a) :
    a ^ (-p) ≤ b ^ (-p) := by
  have ha : 0 < a := lt_of_lt_of_le hb h
  rw [Real.rpow_neg ha.le, Real.rpow_neg hb.le]
  have h1 : b ^ p ≤ a ^ p := Real.rpow_le_rpow hb.le h hp.le
  have h2 : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  first
    | exact inv_anti₀ h2 h1
    | exact inv_le_inv_of_le h2 h1
    | exact (inv_le_inv₀ (lt_of_lt_of_le h2 h1) h2).mpr h1

lemma rpow_neg_decay {p : ℝ} (hp : 0 < p) {b : ℝ} (hb : 0 < b) :
    ∀ (d : ℕ) {a : ℝ}, (4 / 3 : ℝ) ^ d * b ≤ a →
      a ^ (-p) ≤ b ^ (-p) * (((3 / 4 : ℝ) ^ p) ^ d) := by
  intro d
  induction d with
  | zero =>
    intro a h
    have h' : b ≤ a := by simpa using h
    simpa using rpow_neg_le' hp hb h'
  | succ d ih =>
    intro a h
    have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ d * b := by positivity
    have h1 : (4 / 3 : ℝ) ^ (d + 1) * b = (4 / 3) * ((4 / 3 : ℝ) ^ d * b) := by ring
    have h' : (4 / 3 : ℝ) ^ d * b ≤ (3 / 4) * a := by linarith
    have ha0 : 0 < a := by
      have : (0 : ℝ) < (4 / 3 : ℝ) ^ (d + 1) * b := by positivity
      linarith
    have hq : (0 : ℝ) < (3 / 4 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    have hmul : ((3 / 4 : ℝ) * a) ^ (-p) = ((3 / 4 : ℝ) ^ p)⁻¹ * a ^ (-p) := by
      rw [Real.mul_rpow (by norm_num) ha0.le, Real.rpow_neg (show (0 : ℝ) ≤ 3 / 4 by norm_num) p]
    have h2 := ih h'
    rw [hmul] at h2
    have h3 : a ^ (-p) = (3 / 4 : ℝ) ^ p * (((3 / 4 : ℝ) ^ p)⁻¹ * a ^ (-p)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
    calc a ^ (-p) = (3 / 4 : ℝ) ^ p * (((3 / 4 : ℝ) ^ p)⁻¹ * a ^ (-p)) := h3
      _ ≤ (3 / 4 : ℝ) ^ p * (b ^ (-p) * (((3 / 4 : ℝ) ^ p) ^ d)) :=
          mul_le_mul_of_nonneg_left h2 hq.le
      _ = b ^ (-p) * (((3 / 4 : ℝ) ^ p) ^ (d + 1)) := by ring

lemma sum_rpow_neg_le {p : ℝ} (hp : 0 < p) {T : ℝ} (hT : 0 < T) (s : ℕ) (a : ℕ → ℝ)
    (hT' : ∀ i < s, T ≤ a i) (hstep : ∀ i, i + 1 < s → a (i + 1) ≤ 3 / 4 * a i) :
    ∑ i ∈ range s, a i ^ (-p) ≤ T ^ (-p) / (1 - ((3 / 4 : ℝ) ^ p)) := by
  have hlow : ∀ d i : ℕ, i + d + 1 = s → (4 / 3 : ℝ) ^ d * T ≤ a i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      have : i < s := by omega
      simpa using hT' i this
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 := hstep i (by omega)
      have h3 : (4 / 3 : ℝ) ^ (d + 1) * T = (4 / 3) * ((4 / 3 : ℝ) ^ d * T) := by ring
      linarith
  have hq0 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ p := (Real.rpow_pos_of_pos (by norm_num) p).le
  have hq1 : (3 / 4 : ℝ) ^ p < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hp
  calc ∑ i ∈ range s, a i ^ (-p)
      ≤ ∑ i ∈ range s, T ^ (-p) * (((3 / 4 : ℝ) ^ p) ^ (s - 1 - i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i < s := Finset.mem_range.mp hi
        exact rpow_neg_decay hp hT (s - 1 - i) (hlow (s - 1 - i) i (by omega))
    _ = T ^ (-p) * ∑ j ∈ range s, ((3 / 4 : ℝ) ^ p) ^ j := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_range_reflect (fun j => ((3 / 4 : ℝ) ^ p) ^ j) s
    _ ≤ T ^ (-p) * (1 / (1 - ((3 / 4 : ℝ) ^ p))) :=
        mul_le_mul_of_nonneg_left (geom_sum_le' hq0 hq1 s) (Real.rpow_nonneg hT.le _)
    _ = T ^ (-p) / (1 - ((3 / 4 : ℝ) ^ p)) := by rw [mul_one_div]

lemma prod_one_add_le (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (1 - ∑ i ∈ range n, x i) * ∏ i ∈ range n, (1 + x i) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hX : 0 ≤ ∑ i ∈ range n, x i := Finset.sum_nonneg (fun i _ => hx i)
    have hP : 0 ≤ ∏ i ∈ range n, (1 + x i) :=
      Finset.prod_nonneg (fun i _ => by linarith [hx i])
    have hxn := hx n
    set X := ∑ i ∈ range n, x i
    set P := ∏ i ∈ range n, (1 + x i)
    have h1 : (1 - (X + x n)) * (P * (1 + x n)) = (1 - X) * P - P * (X * x n + x n ^ 2) := by
      ring
    have h2 : 0 ≤ P * (X * x n + x n ^ 2) :=
      mul_nonneg hP (add_nonneg (mul_nonneg hX hxn) (sq_nonneg _))
    linarith

lemma prod_one_add_le_two (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ)
    (hX : ∑ i ∈ range n, x i ≤ 1 / 2) :
    ∏ i ∈ range n, (1 + x i) ≤ 1 + 2 * ∑ i ∈ range n, x i := by
  have h := prod_one_add_le x hx n
  have hX0 : 0 ≤ ∑ i ∈ range n, x i := Finset.sum_nonneg (fun i _ => hx i)
  set X := ∑ i ∈ range n, x i
  set P := ∏ i ∈ range n, (1 + x i)
  by_contra hcon
  push_neg at hcon
  have h1 : 0 < 1 - X := by linarith
  have h2 : 1 ≤ (1 - X) * (1 + 2 * X) := by
    nlinarith [mul_nonneg hX0 (by linarith : (0 : ℝ) ≤ 1 - 2 * X)]
  have h3 : (1 - X) * (1 + 2 * X) < (1 - X) * P := mul_lt_mul_of_pos_left hcon h1
  linarith

lemma chain_H (x H : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ)
    (hstep : ∀ i < n, H i ≤ (1 + x i) * H (i + 1) + x i) :
    ∀ j ≤ n, 1 + H 0 ≤ (∏ i ∈ range j, (1 + x i)) * (1 + H j) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hstep j (by omega)
    have hP : 0 ≤ ∏ i ∈ range j, (1 + x i) :=
      Finset.prod_nonneg (fun i _ => by linarith [hx i])
    rw [Finset.prod_range_succ]
    have h3 : 1 + H j ≤ (1 + x j) * (1 + H (j + 1)) := by nlinarith [h2]
    calc 1 + H 0 ≤ (∏ i ∈ range j, (1 + x i)) * (1 + H j) := h1
      _ ≤ (∏ i ∈ range j, (1 + x i)) * ((1 + x j) * (1 + H (j + 1))) :=
          mul_le_mul_of_nonneg_left h3 hP
      _ = (∏ i ∈ range j, (1 + x i)) * (1 + x j) * (1 + H (j + 1)) := by ring

/-- The conclusion `H₁ ≤ 2 H_s + 2X` of the reverse recursion. -/
lemma chain_final (x H : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (s : ℕ)
    (hHs : 0 ≤ H s)
    (hstep : ∀ i < s, H i ≤ (1 + x i) * H (i + 1) + x i)
    (hX : ∑ i ∈ range s, x i ≤ 1 / 2) :
    H 0 ≤ 2 * H s + 2 * ∑ i ∈ range s, x i := by
  have h1 := chain_H x H hx s hstep s le_rfl
  have h2 := prod_one_add_le_two x hx s hX
  have hX0 : 0 ≤ ∑ i ∈ range s, x i := Finset.sum_nonneg (fun i _ => hx i)
  have h3 : (∏ i ∈ range s, (1 + x i)) * (1 + H s) ≤ (1 + 2 * ∑ i ∈ range s, x i) * (1 + H s) :=
    mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.2 hX) hHs]

lemma tele_sum (n : ℕ) :
    ∑ j ∈ range n, ((1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j) = 4 - (2 * n + 4) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

lemma tele_sum_le (n : ℕ) : ∑ j ∈ range n, ((1 + (j : ℝ)) * (1 / 2 : ℝ) ^ j) ≤ 4 := by
  rw [tele_sum]
  have : 0 ≤ (2 * (n : ℝ) + 4) * (1 / 2 : ℝ) ^ n := by positivity
  linarith

lemma geom_half_le (n : ℕ) : ∑ j ∈ range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
  have h := geom_sum_le' (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num) n
  have h2 : (1 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [h2] at h
  exact h

lemma geom_eighth_le (n : ℕ) : ∑ j ∈ range n, (1 / 8 : ℝ) ^ j ≤ 8 / 7 := by
  have h := geom_sum_le' (r := (1 / 8 : ℝ)) (by norm_num) (by norm_num) n
  have h2 : (1 : ℝ) / (1 - 1 / 8) = 8 / 7 := by norm_num
  rw [h2] at h
  exact h

end LocalCount.L4
