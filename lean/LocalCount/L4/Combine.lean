import LocalCount.L4.Contracts

/-!
# Numerical combination of the dense and sparse estimates (plan, section 6)

`combine`: `DenseBound B` and `SparseBound S` give one constant for `LocalCountBound`, using the
split `d (log n)^6 ≤ n²` (sparse estimate) versus `d (log n)^6 > n²` (dense estimate).
-/

open Finset

noncomputable section

namespace LocalCount.L4

lemma one_le_pow_aux {K : ℝ} (hK : 1 ≤ K) (k : ℕ) : 1 ≤ K ^ k := by
  first
    | exact one_le_pow₀ hK
    | exact one_le_pow_of_one_le' hK k
    | exact one_le_pow_of_one_le hK k

lemma pow_le_pow_aux {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  first
    | exact pow_le_pow_left₀ h0 h k
    | exact pow_le_pow_left h0 h k

/-- Real `x^7 ≤ n^(1/20)` for large `n`, with `x = log n`. -/
lemma log_pow7_le : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (Real.log n) ^ 7 ≤ (n : ℝ) ^ ((1 : ℝ) / 20) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (280 : ℝ) ^ 7 := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; norm_num
  refine ⟨⌈K ^ 40⌉₊, fun n hn => ?_⟩
  have hnK : K ^ 40 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have hK40 : 1 ≤ K ^ 40 := one_le_pow_aux hK1 40
  have hn1 : (1 : ℝ) ≤ n := le_trans hK40 hnK
  have hnpos : (0 : ℝ) < n := by linarith
  have hy : 0 < (n : ℝ) ^ ((1 : ℝ) / 280) := Real.rpow_pos_of_pos hnpos _
  have hlogy : Real.log ((n : ℝ) ^ ((1 : ℝ) / 280)) = (1 : ℝ) / 280 * Real.log n :=
    Real.log_rpow hnpos _
  have hly : Real.log ((n : ℝ) ^ ((1 : ℝ) / 280)) ≤ (n : ℝ) ^ ((1 : ℝ) / 280) - 1 :=
    Real.log_le_sub_one_of_pos hy
  have hlog : Real.log n ≤ 280 * (n : ℝ) ^ ((1 : ℝ) / 280) := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h7 : (Real.log n) ^ 7 ≤ (280 * (n : ℝ) ^ ((1 : ℝ) / 280)) ^ 7 :=
    pow_le_pow_aux hlog0 hlog 7
  have hy7 : ((n : ℝ) ^ ((1 : ℝ) / 280)) ^ 7 = (n : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
    norm_num
  have hKz : (K ^ 40) ^ ((1 : ℝ) / 40) = K := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ K by linarith)]
    norm_num
  have hz : K ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
    have := Real.rpow_le_rpow (by linarith) hnK (by norm_num : (0 : ℝ) ≤ 1 / 40)
    rw [hKz] at this
    exact this
  have hz0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := Real.rpow_nonneg hnpos.le _
  have hsq : (n : ℝ) ^ ((1 : ℝ) / 20) = (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  calc (Real.log n) ^ 7 ≤ (280 * (n : ℝ) ^ ((1 : ℝ) / 280)) ^ 7 := h7
    _ = K * (n : ℝ) ^ ((1 : ℝ) / 40) := by rw [mul_pow, hy7, hK]
    _ ≤ (n : ℝ) ^ ((1 : ℝ) / 40) * (n : ℝ) ^ ((1 : ℝ) / 40) := by
        rw [mul_comm K]
        exact mul_le_mul_of_nonneg_left hz hz0
    _ = (n : ℝ) ^ ((1 : ℝ) / 20) := hsq.symm

lemma div_mono_aux {K C d x : ℝ} (hKC : K ≤ C) (hd : 0 ≤ d) (hx : 0 < x) :
    K * d / x ≤ C * d / x := by
  have h1 : K * d ≤ C * d := mul_le_mul_of_nonneg_right hKC hd
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hx.le)

/-- Sparse case. -/
lemma sparse_case {S : ℝ} (hS : 1 ≤ S) (hs : SparseBound S) {n d : ℕ} (H : SignMatrix n)
    (hn : 4 ≤ n) (hx1 : 1 ≤ Real.log n) (hnd : n ≤ d) (hd2 : d ≤ n ^ 2)
    (hsplit : (d : ℝ) * Real.log n ^ 6 ≤ (n : ℝ) ^ 2) :
    Real.log (max 1 (localCount H d : ℝ)) ≤ 4 * S * d / Real.log n := by
  have h := hs n (by omega) H d hnd hd2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log n := ⟨_, rfl⟩
  rw [← hx] at hx1 hsplit
  rw [← hx]
  have hx0 : 0 < x := by linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hndR : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have hd2R : (d : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hd2
  have hnpos : (0 : ℝ) < n := by linarith
  have hdpos : (0 : ℝ) < d := by linarith
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos hnpos 2
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt ((d : ℝ) / (n : ℝ) ^ 2) := ⟨_, rfl⟩
  rw [← hsdef] at h
  have hs0 : 0 ≤ s := by rw [hsdef]; exact Real.sqrt_nonneg _
  have hs2 : s ^ 2 = (d : ℝ) / (n : ℝ) ^ 2 := by
    rw [hsdef]; exact Real.sq_sqrt (div_nonneg hdpos.le hn2pos.le)
  have ht2 : (s * x ^ 3) ^ 2 ≤ 1 := by
    have e : (s * x ^ 3) ^ 2 = ((d : ℝ) * x ^ 6) / (n : ℝ) ^ 2 := by
      rw [mul_pow, hs2]; ring
    rw [e]
    exact (div_le_one hn2pos).mpr hsplit
  have ht : s * x ^ 3 ≤ 1 := by
    have ht0 : 0 ≤ s * x ^ 3 := mul_nonneg hs0 (pow_pos hx0 3).le
    by_contra hcon
    push_neg at hcon
    nlinarith [mul_pos (sub_pos.2 hcon) (sub_pos.2 hcon)]
  have hs_le : s ≤ 1 / x ^ 3 := by
    rw [le_div_iff₀ (pow_pos hx0 3)]
    exact ht
  -- the logarithm factor
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log (Real.exp 1 / ((d : ℝ) / (n : ℝ) ^ 2)) := ⟨_, rfl⟩
  rw [← hLdef] at h
  have hL : L = 1 + 2 * x - Real.log d := by
    rw [hLdef, Real.log_div (Real.exp_pos 1).ne' (div_pos hdpos hn2pos).ne', Real.log_exp,
      Real.log_div hdpos.ne' hn2pos.ne', Real.log_pow, hx]
    push_cast
    ring
  have hlogd1 : x ≤ Real.log d := by
    rw [hx]; exact Real.log_le_log hnpos hndR
  have hlogd2 : Real.log d ≤ 2 * x := by
    have := Real.log_le_log hdpos hd2R
    rw [Real.log_pow] at this
    rw [hx]; push_cast at this; linarith
  have hL1 : L ≤ 2 * x := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hL2 : L ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_aux hL0 hL1 2
  have h1 : s * L ^ 2 ≤ (1 / x ^ 3) * (2 * x) ^ 2 :=
    mul_le_mul hs_le hL2 (sq_nonneg L) (div_nonneg zero_le_one (pow_pos hx0 3).le)
  have hSd : 0 ≤ S * (d : ℝ) := mul_nonneg (by linarith) hdpos.le
  have h2 : S * d * s * L ^ 2 ≤ S * d * ((1 / x ^ 3) * (2 * x) ^ 2) := by
    calc S * d * s * L ^ 2 = (S * d) * (s * L ^ 2) := by ring
      _ ≤ (S * d) * ((1 / x ^ 3) * (2 * x) ^ 2) := mul_le_mul_of_nonneg_left h1 hSd
  have h3 : S * d * ((1 / x ^ 3) * (2 * x) ^ 2) = 4 * S * d / x := by
    first
      | (field_simp; ring)
      | field_simp
      | ring
  linarith

/-- Dense case. -/
lemma dense_case {B : ℝ} (hB : 1 ≤ B) (hd : DenseBound B) {n d : ℕ} (H : SignMatrix n)
    (hn : 4 ≤ n) (hx1 : 1 ≤ Real.log n)
    (hx7 : Real.log n ^ 7 ≤ (n : ℝ) ^ ((1 : ℝ) / 20)) (hnd : n ≤ d) (hd2 : d ≤ n ^ 2)
    (hsplit : (n : ℝ) ^ 2 < (d : ℝ) * Real.log n ^ 6) :
    Real.log (max 1 (localCount H d : ℝ)) ≤ (54 * B + 5) * d / Real.log n := by
  have h := hd n hn H d hnd hd2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log n := ⟨_, rfl⟩
  rw [← hx] at h hx1 hx7 hsplit
  rw [← hx]
  have hx0 : 0 < x := by linarith
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) ≤ n := hnpos.le
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (n : ℝ) ^ ((39 : ℝ) / 20) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (n : ℝ) ^ ((1 : ℝ) / 20) := ⟨_, rfl⟩
  rw [← hQ] at h
  rw [← hP] at hx7
  have hQ0 : 0 ≤ Q := by rw [hQ]; exact Real.rpow_nonneg hn0 _
  have hP0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg hn0 _
  have hPQ : P * Q = (n : ℝ) ^ 2 := by
    rw [hP, hQ, ← Real.rpow_add hnpos, show (1 : ℝ) / 20 + 39 / 20 = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hx6 : 0 < x ^ 6 := pow_pos hx0 6
  have hQx : Q * x ≤ d := by
    have h1 : x ^ 6 * (Q * x) ≤ x ^ 6 * d := by
      calc x ^ 6 * (Q * x) = x ^ 7 * Q := by ring
        _ ≤ P * Q := mul_le_mul_of_nonneg_right hx7 hQ0
        _ = (n : ℝ) ^ 2 := hPQ
        _ ≤ x ^ 6 * d := by nlinarith [hsplit]
    exact le_of_mul_le_mul_left h1 hx6
  have hQd : Q ≤ d / x := by
    rw [le_div_iff₀ hx0]; exact hQx
  -- small terms
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hlogn1 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + x := by
    have h1 : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * n) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (show (2 : ℝ) ≠ 0 by norm_num) hnpos.ne', ← hx] at h1
    exact h1
  have e1 : (n : ℝ) * Real.log 2 ≤ n * x := mul_le_mul_of_nonneg_left (by linarith) hn0
  have e2 : (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ n * (2 * x) :=
    mul_le_mul_of_nonneg_left (by linarith) hn0
  have hxx : x ≤ x ^ 7 := by
    have : 1 ≤ x ^ 6 := one_le_pow_aux hx1 6
    nlinarith
  have hnP : (n : ℝ) * P ≤ Q := by
    rw [hP, hQ]
    calc (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 20) = (n : ℝ) ^ ((1 : ℝ) + 1 / 20) := by
          rw [Real.rpow_add hnpos, Real.rpow_one]
      _ ≤ (n : ℝ) ^ ((39 : ℝ) / 20) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have e3 : (n : ℝ) * x ≤ Q := by
    have : (n : ℝ) * x ≤ n * P := mul_le_mul_of_nonneg_left (by linarith) hn0
    linarith
  have hsmall : (n : ℝ) * Real.log 2 + 2 * n * Real.log ((n : ℝ) + 1) ≤ 5 * (d / x) := by
    have : (n : ℝ) * Real.log 2 + 2 * n * Real.log ((n : ℝ) + 1) ≤ 5 * Q := by nlinarith
    linarith
  have hBQ : 6 * B * Q ≤ 6 * B * (d / x) :=
    mul_le_mul_of_nonneg_left hQd (by linarith)
  have hfin : (54 * B + 5) * d / x = 48 * B * d / x + 6 * B * (d / x) + 5 * (d / x) := by
    ring
  rw [hfin]
  linarith

/-- The bounded cases. -/
lemma small_case {n d N : ℕ} (H : SignMatrix n) (hn : 2 ≤ n) (hnN : n ≤ N) (hnd : n ≤ d) :
    Real.log (max 1 (localCount H d : ℝ)) ≤ (N : ℝ) * Real.log N * d / Real.log n := by
  have hcard : localCount H d ≤ (2 ^ n) ^ n := by
    unfold localCount
    calc ((hadamards n).filter fun Y => hdist H Y ≤ d).card ≤ (hadamards n).card :=
          Finset.card_filter_le _ _
      _ ≤ Fintype.card (SignMatrix n) := Finset.card_le_univ _
      _ = (2 ^ n) ^ n := by
          simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnNR : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hndR : (n : ℝ) ≤ d := by exact_mod_cast hnd
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hx0 : 0 < Real.log n := Real.log_pos (by linarith)
  have hlogn_N : Real.log n ≤ Real.log N := Real.log_le_log (by linarith) hnNR
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hcardR : (localCount H d : ℝ) ≤ ((2 : ℝ) ^ n) ^ n := by exact_mod_cast hcard
  have h1 : (1 : ℝ) ≤ ((2 : ℝ) ^ n) ^ n := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow_aux (by norm_num) n
    exact one_le_pow_aux this n
  have h2 : Real.log (max 1 (localCount H d : ℝ)) ≤ Real.log (((2 : ℝ) ^ n) ^ n) :=
    Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le h1 hcardR)
  rw [Real.log_pow, Real.log_pow] at h2
  rw [le_div_iff₀ hx0]
  have h3 : (n : ℝ) * ((n : ℝ) * Real.log 2) ≤ n * n := by
    have : (n : ℝ) * Real.log 2 ≤ n := mul_le_of_le_one_right hn0 hlog2
    exact mul_le_mul_of_nonneg_left this hn0
  have h4 : (n : ℝ) * n * Real.log n ≤ d * N * Real.log N :=
    mul_le_mul (mul_le_mul hndR hnNR hn0 hd0) hlogn_N hx0.le (mul_nonneg hd0 hN0)
  have h5 : (n : ℝ) * ((n : ℝ) * Real.log 2) * Real.log n ≤ n * n * Real.log n :=
    mul_le_mul_of_nonneg_right h3 hx0.le
  calc Real.log (max 1 (localCount H d : ℝ)) * Real.log n
      ≤ ((n : ℝ) * ((n : ℝ) * Real.log 2)) * Real.log n :=
        mul_le_mul_of_nonneg_right h2 hx0.le
    _ ≤ n * n * Real.log n := h5
    _ ≤ d * N * Real.log N := h4
    _ = N * Real.log N * d := by ring

/-- **Combination lemma.** -/
theorem combine {B S : ℝ} (hB : 1 ≤ B) (hS : 1 ≤ S)
    (hd : DenseBound B) (hs : SparseBound S) : ∃ C : ℝ, 0 < C ∧ LocalCountBound C := by
  obtain ⟨N1, hN1⟩ := log_pow7_le
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N1 + 4 := ⟨_, rfl⟩
  refine ⟨max (max (4 * S) (54 * B + 5)) ((N : ℝ) * Real.log N), ?_, ?_⟩
  · exact lt_of_lt_of_le (by linarith : (0 : ℝ) < 4 * S)
      (le_trans (le_max_left _ _) (le_max_left _ _))
  intro n hn2 H d hnd hd2
  have hx0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn2)
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  by_cases hnN : N ≤ n
  · have hn4 : 4 ≤ n := by omega
    have hx7 := hN1 n (by omega)
    have hx1 : 1 ≤ Real.log n := by
      have he : Real.exp 1 ≤ (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
        linarith
      have := Real.log_le_log (Real.exp_pos 1) he
      rw [Real.log_exp] at this
      exact this
    by_cases hsplit : (d : ℝ) * Real.log n ^ 6 ≤ (n : ℝ) ^ 2
    · have h := sparse_case hS hs H hn4 hx1 hnd hd2 hsplit
      refine le_trans h (div_mono_aux ?_ hdR hx0)
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have h := dense_case hB hd H hn4 hx1 hx7 hnd hd2 (not_le.mp hsplit)
      refine le_trans h (div_mono_aux ?_ hdR hx0)
      exact le_trans (le_max_right _ _) (le_max_left _ _)
  · have hnN' : n ≤ N := by omega
    have h := small_case (N := N) H hn2 hnN' hnd
    exact le_trans h (div_mono_aux (le_max_right _ _) hdR hx0)

end LocalCount.L4
