import Mathlib

/-!
# L4+ package D1: the explicit dual catalogue bound

`dualBound` is copied from Blackthorn's `HadamardCount.Counting.Multiscale.dualBound`
(`MultiscalePrefixes.lean`, line 568) with the same coercions. The main result bounds its
logarithm at `k = ⌊m^{1/10}⌋`, `w = (log m)/10` and `R ∈ [2, 2 log²(3m)]` by
`10^7 · m^{2/5} · log(3m)^4`, which is the `cheap_classes` bound with `m0 = 3`, `Cnu = 10^7`.
-/

noncomputable section

namespace LocalCount.L4Plus

/-- The bound `k₀ C_ball^{k₀} (4 N_row + 2)^{k₀}` (Blackthorn's `dualBound`). -/
def dualBound (n k₀ : ℕ) (w R : ℝ) : ℝ :=
  let σ : ℝ := 10 * (Real.log (n : ℝ) + 2)
  let spanRadius : ℝ := 33 * Real.exp w * Real.sqrt (k₀ : ℝ)
  let C_ball : ℝ := (3 / 2 : ℝ) * Real.exp (Real.pi * σ ^ 2 * spanRadius ^ 2)
  let N_row : ℕ := Nat.ceil (R * Real.sqrt (n : ℝ)) + 1
  (k₀ : ℝ) * C_ball ^ k₀ * ((4 * N_row + 2 : ℕ) : ℝ) ^ k₀

/-- The exponent `π σ² s²` inside `C_ball`. -/
def dualP (n k : ℕ) (w : ℝ) : ℝ :=
  Real.pi * (10 * (Real.log (n : ℝ) + 2)) ^ 2 * (33 * Real.exp w * Real.sqrt (k : ℝ)) ^ 2

/-- The natural number `4 N_row + 2`. -/
def dualM (n : ℕ) (R : ℝ) : ℕ := 4 * (Nat.ceil (R * Real.sqrt (n : ℝ)) + 1) + 2

theorem dualBound_eq (n k : ℕ) (w R : ℝ) :
    dualBound n k w R =
      (k : ℝ) * ((3 / 2 : ℝ) * Real.exp (dualP n k w)) ^ k * ((dualM n R : ℕ) : ℝ) ^ k := rfl

theorem log_prod3 {k : ℕ} {C M : ℝ} (hk : 1 ≤ k) (hC : 0 < C) (hM : 0 < M) :
    Real.log ((k : ℝ) * C ^ k * M ^ k) =
      Real.log k + k * Real.log C + k * Real.log M := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [Real.log_mul (mul_pos hk0 (pow_pos hC k)).ne' (pow_pos hM k).ne',
    Real.log_mul hk0.ne' (pow_pos hC k).ne', Real.log_pow, Real.log_pow]

theorem log_dualBound_eq (n k : ℕ) (hk : 1 ≤ k) (w R : ℝ) :
    Real.log (dualBound n k w R) =
      Real.log k + k * Real.log (3 / 2) + k * dualP n k w
        + k * Real.log ((dualM n R : ℕ) : ℝ) := by
  have hC : 0 < (3 / 2 : ℝ) * Real.exp (dualP n k w) := by positivity
  have hM : (0 : ℝ) < ((dualM n R : ℕ) : ℝ) := Nat.cast_pos.mpr (by unfold dualM; omega)
  rw [dualBound_eq, log_prod3 hk hC hM,
    Real.log_mul (show (3 / 2 : ℝ) ≠ 0 by norm_num) (Real.exp_pos (dualP n k w)).ne',
    Real.log_exp]
  ring

theorem sq_le_sq_of_le {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) : a ^ 2 ≤ b ^ 2 := by
  have := mul_self_le_mul_self h0 h
  calc a ^ 2 = a * a := sq a
    _ ≤ b * b := this
    _ = b ^ 2 := (sq b).symm

theorem sqrt_le_self_of_one_le {x : ℝ} (h : 1 ≤ x) : Real.sqrt x ≤ x := by
  have h1 : (1 : ℝ) ≤ Real.sqrt x := by
    have := Real.sqrt_le_sqrt h
    simpa using this
  have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ x by linarith)
  nlinarith

theorem pow_chain {x : ℝ} (h : 1 ≤ x) : x ≤ x ^ 2 ∧ x ^ 2 ≤ x ^ 4 ∧ 1 ≤ x ^ 4 := by
  have h1 : x ≤ x ^ 2 := by nlinarith
  have h2 : 1 ≤ x ^ 2 := by nlinarith
  have h3 : x ^ 2 ≤ x ^ 4 := by
    calc x ^ 2 = x ^ 2 * 1 := by ring
      _ ≤ x ^ 2 * x ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg x)
      _ = x ^ 4 := by ring
  exact ⟨h1, h3, le_trans h2 h3⟩

/-- **D1.** `log dualBound ≤ 10^7 · m^{2/5} · log(3m)^4` at the parameters of `cheap_classes`. -/
theorem log_dualBound_le (m : ℕ) (hm : 3 ≤ m) (R : ℝ) (hR2 : 2 ≤ R)
    (hR : R ≤ 2 * Real.log (3 * m) ^ 2) :
    Real.log (dualBound m ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ (Real.log m / 10) R) ≤
      10000000 * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith
  have hlm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
  have hℓ1 : 1 ≤ Real.log (3 * m) := by
    rw [Real.le_log_iff_exp_le (show (0 : ℝ) < 3 * m by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlm : Real.log m ≤ Real.log (3 * m) := Real.log_le_log hmpos (by linarith)
  have ht1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := Real.one_le_rpow hm1 (by norm_num)
  have hew : Real.exp (Real.log m / 10) = (m : ℝ) ^ ((1 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hmpos]
    congr 1
    ring
  have ht4 : ((m : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 = (m : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmpos.le]
    norm_num
  have hsqrtm : Real.sqrt m ≤ m := sqrt_le_self_of_one_le hm1
  generalize Real.log (3 * (m : ℝ)) = ℓ at *
  generalize (m : ℝ) ^ ((1 : ℝ) / 10) = t at *
  generalize (m : ℝ) ^ ((2 : ℝ) / 5) = T at *
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊t⌋₊ := ⟨_, rfl⟩
  rw [← hk]
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.le_floor (by exact_mod_cast ht1)
  have hkt : (k : ℝ) ≤ t := by
    rw [hk]
    exact Nat.floor_le (by linarith)
  have hk1r : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < k := by linarith
  obtain ⟨ht_sq, ht24, ht4'⟩ := pow_chain ht1
  obtain ⟨hℓ_sq, hℓ24, hℓ4⟩ := pow_chain hℓ1
  have htT : t ≤ T := by
    have := le_trans ht_sq ht24
    rwa [ht4] at this
  have hkT : (k : ℝ) ≤ T := hkt.trans htT
  have hT0 : 0 < T := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hℓ4T : T ≤ T * ℓ ^ 4 := le_mul_of_one_le_right hT0.le hℓ4
  have hℓℓ4 : ℓ ≤ ℓ ^ 4 := le_trans hℓ_sq hℓ24
  -- the three pieces
  have hσ0 : 0 ≤ 10 * (Real.log m + 2) := by linarith
  have hσ : 10 * (Real.log m + 2) ≤ 30 * ℓ := by linarith
  have hσ2 : (10 * (Real.log m + 2)) ^ 2 ≤ 900 * ℓ ^ 2 := by
    have := sq_le_sq_of_le hσ0 hσ
    calc (10 * (Real.log m + 2)) ^ 2 ≤ (30 * ℓ) ^ 2 := this
      _ = 900 * ℓ ^ 2 := by ring
  have hsq : Real.sqrt (k : ℝ) ^ 2 = k := Real.sq_sqrt (Nat.cast_nonneg k)
  have hs2 : (33 * Real.exp (Real.log m / 10) * Real.sqrt (k : ℝ)) ^ 2 = 1089 * t ^ 2 * k := by
    rw [hew, mul_pow, mul_pow, hsq]
    ring
  have hP : dualP m k (Real.log m / 10) ≤ 3920400 * ℓ ^ 2 * t ^ 2 * k := by
    unfold dualP
    rw [hs2]
    have h1 : Real.pi * (10 * (Real.log m + 2)) ^ 2 ≤ 4 * (900 * ℓ ^ 2) :=
      mul_le_mul Real.pi_le_four hσ2 (sq_nonneg _) (by norm_num)
    have h2 : 0 ≤ 1089 * t ^ 2 * (k : ℝ) := by positivity
    calc Real.pi * (10 * (Real.log m + 2)) ^ 2 * (1089 * t ^ 2 * k)
        ≤ 4 * (900 * ℓ ^ 2) * (1089 * t ^ 2 * k) := mul_le_mul_of_nonneg_right h1 h2
      _ = 3920400 * ℓ ^ 2 * t ^ 2 * k := by ring
  have hk2 : (k : ℝ) ^ 2 ≤ t ^ 2 := sq_le_sq_of_le hkpos.le hkt
  have hkP : (k : ℝ) * dualP m k (Real.log m / 10) ≤ 3920400 * (T * ℓ ^ 4) := by
    have hℓ2T : ℓ ^ 2 * T ≤ ℓ ^ 4 * T := mul_le_mul_of_nonneg_right hℓ24 hT0.le
    calc (k : ℝ) * dualP m k (Real.log m / 10)
        ≤ k * (3920400 * ℓ ^ 2 * t ^ 2 * k) := mul_le_mul_of_nonneg_left hP hkpos.le
      _ = 3920400 * ℓ ^ 2 * (t ^ 2 * k ^ 2) := by ring
      _ ≤ 3920400 * ℓ ^ 2 * (t ^ 2 * t ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk2 (sq_nonneg t)) (by positivity)
      _ = 3920400 * (ℓ ^ 2 * T) := by rw [← ht4]; ring
      _ ≤ 3920400 * (ℓ ^ 4 * T) := by linarith
      _ = 3920400 * (T * ℓ ^ 4) := by ring
  -- log k and log (3/2)
  have hlogk : Real.log k ≤ T * ℓ ^ 4 := by
    have := Real.log_le_sub_one_of_pos hkpos
    linarith
  have hl32 : Real.log (3 / 2) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 / 2 by norm_num)
    linarith
  have hk32 : (k : ℝ) * Real.log (3 / 2) ≤ T * ℓ ^ 4 := by
    have := mul_le_mul_of_nonneg_left hl32 hkpos.le
    linarith
  -- log M
  have hceil : ((Nat.ceil (R * Real.sqrt m) : ℕ) : ℝ) < R * Real.sqrt m + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
  have hRs : R * Real.sqrt m ≤ 2 * ℓ ^ 2 * m :=
    calc R * Real.sqrt m ≤ (2 * ℓ ^ 2) * Real.sqrt m :=
          mul_le_mul_of_nonneg_right hR (Real.sqrt_nonneg _)
      _ ≤ (2 * ℓ ^ 2) * m := mul_le_mul_of_nonneg_left hsqrtm (by positivity)
  have hMcast : ((dualM m R : ℕ) : ℝ) = 4 * (((Nat.ceil (R * Real.sqrt m) : ℕ) : ℝ) + 1) + 2 := by
    unfold dualM
    push_cast <;> ring
  have hLM : 1 ≤ ℓ ^ 2 * m := by
    have h := mul_le_mul (le_trans hℓ1 hℓ_sq) hm1 zero_le_one (by positivity)
    simpa using h
  have hMle : ((dualM m R : ℕ) : ℝ) ≤ 18 * (ℓ ^ 2 * m) := by
    rw [hMcast]
    linarith
  have hMpos : (0 : ℝ) < ((dualM m R : ℕ) : ℝ) := Nat.cast_pos.mpr (by unfold dualM; omega)
  have hlogM1 : Real.log ((dualM m R : ℕ) : ℝ) ≤ Real.log (18 * (ℓ ^ 2 * m)) :=
    Real.log_le_log hMpos hMle
  have hlog18 : Real.log (18 * (ℓ ^ 2 * m)) =
      Real.log 18 + (2 * Real.log ℓ + Real.log m) := by
    rw [Real.log_mul (show (18 : ℝ) ≠ 0 by norm_num) (mul_pos (pow_pos hℓ0 2) hmpos).ne',
      Real.log_mul (pow_pos hℓ0 2).ne' hmpos.ne', Real.log_pow] <;> norm_num
  have h18 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 18 by norm_num)
  have hlℓ := Real.log_le_sub_one_of_pos hℓ0
  have hlogM : Real.log ((dualM m R : ℕ) : ℝ) ≤ 20 * ℓ := by
    linarith
  have hkM : (k : ℝ) * Real.log ((dualM m R : ℕ) : ℝ) ≤ 20 * (T * ℓ ^ 4) := by
    have h20 : 20 * ℓ ≤ 20 * ℓ ^ 4 := by linarith
    calc (k : ℝ) * Real.log ((dualM m R : ℕ) : ℝ) ≤ k * (20 * ℓ) :=
          mul_le_mul_of_nonneg_left hlogM hkpos.le
      _ ≤ T * (20 * ℓ ^ 4) := mul_le_mul hkT h20 (by linarith) hT0.le
      _ = 20 * (T * ℓ ^ 4) := by ring
  rw [log_dualBound_eq m k hk1]
  have hpos : 0 ≤ T * ℓ ^ 4 := mul_nonneg hT0.le (pow_pos hℓ0 4).le
  linarith

end LocalCount.L4Plus

#print axioms LocalCount.L4Plus.log_dualBound_le
