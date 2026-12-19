import LocalCount.Level.Entropy

/-!
# Gibbs corollaries (plan item E1)

* `ent_int_array_le` : for a random integer array `X ∈ ℤ^N`,
  `H(X) ≤ λ 𝔼‖X‖₁ + N log((1+e^{-λ})/(1-e^{-λ}))`.
* `log_card_l1_le`, `log_card_l1_explicit` : the number of integer vectors with `‖x‖₁ ≤ s` is at most
  `(3eN/s)^s` (the `ℓ¹` count used for messages (M4), (M5)).
* `ent_subset_le` : a random subset `E ⊆ [m]` with `𝔼|E| ≤ s ≤ m/2` has `H(E) ≤ s log(em/s)`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-- The `ℓ¹` norm of an integer array. -/
def l1 {N : ℕ} (x : Fin N → ℤ) : ℕ := ∑ i, (x i).natAbs

lemma geomZ (θ : ℝ) (hθ1 : θ < 1) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) M, θ ^ z.natAbs =
      (1 + θ) / (1 - θ) - 2 * θ ^ (M + 1) / (1 - θ) := by
  have h1 : (1 - θ) ≠ 0 := (sub_pos.mpr hθ1).ne'
  induction M with
  | zero =>
    simp
    field_simp
    ring
  | succ M ih =>
    have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
        insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have ha : (-((M + 1 : ℕ) : ℤ)) ∉ insert ((M + 1 : ℕ) : ℤ) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hb : ((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert ha, Finset.sum_insert hb, ih]
    have e1 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    have e2 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by omega
    rw [e1, e2]
    field_simp
    ring

lemma geomZ_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (M : ℕ) :
    ∑ z ∈ Finset.Icc (-(M : ℤ)) M, θ ^ z.natAbs ≤ (1 + θ) / (1 - θ) := by
  rw [geomZ θ hθ1 M]
  have : 0 ≤ 2 * θ ^ (M + 1) / (1 - θ) :=
    div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hθ0 _)) (by linarith)
  linarith

lemma sum_box_l1 (N M : ℕ) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(M : ℤ)) M), θ ^ l1 x ≤
      ((1 + θ) / (1 - θ)) ^ N := by
  have h := Finset.sum_prod_piFinset (ι := Fin N) (Finset.Icc (-(M : ℤ)) M)
    (fun _ z => θ ^ z.natAbs)
  have e : ∀ x : Fin N → ℤ, θ ^ l1 x = ∏ i, θ ^ (x i).natAbs := fun x => by
    unfold l1
    rw [Finset.prod_pow_eq_pow_sum]
  simp_rw [e]
  refine le_trans (le_of_eq h) ?_
  calc ∏ _i : Fin N, ∑ z ∈ Finset.Icc (-(M : ℤ)) M, θ ^ z.natAbs
      ≤ ∏ _i : Fin N, (1 + θ) / (1 - θ) :=
        Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun z _ => pow_nonneg hθ0 _)
          (fun i _ => geomZ_le θ hθ0 hθ1 M)
    _ = ((1 + θ) / (1 - θ)) ^ N := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma exists_box {N : ℕ} (A : Finset (Fin N → ℤ)) : ∃ M : ℕ, ∀ x ∈ A, ∀ i, (x i).natAbs ≤ M := by
  refine ⟨A.sup fun x => Finset.univ.sup fun i => (x i).natAbs, fun x hx i => ?_⟩
  exact (Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun x : Fin N → ℤ => Finset.univ.sup fun i => (x i).natAbs) hx)

lemma mem_box {N M : ℕ} {x : Fin N → ℤ} (h : ∀ i, (x i).natAbs ≤ M) :
    x ∈ Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(M : ℤ)) M) := by
  rw [Fintype.mem_piFinset]
  intro i
  have := h i
  rw [Finset.mem_Icc]
  omega

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

lemma expect_affine (c l : ℝ) (s : Ω → ℝ) :
    P.expect (fun ω => c + l * s ω) = c + l * P.expect s := by
  unfold expect
  calc ∑ ω, P.p ω * (c + l * s ω) = ∑ ω, (c * P.p ω + l * (P.p ω * s ω)) :=
        Finset.sum_congr rfl fun ω _ => by ring
    _ = c * ∑ ω, P.p ω + l * ∑ ω, P.p ω * s ω := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = c + l * ∑ ω, P.p ω * s ω := by rw [P.sum_one, mul_one]

/-- **Entropy of an integer array** against the geometric comparison law. -/
theorem ent_int_array_le {N : ℕ} (X : Ω → Fin N → ℤ) (lam : ℝ) (hlam : 0 < lam) :
    P.ent X ≤ lam * P.expect (fun ω => (l1 (X ω) : ℝ)) +
      N * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) := by
  have hθ0 : 0 < Real.exp (-lam) := Real.exp_pos _
  have hθ1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = Real.exp (-lam) := ⟨_, rfl⟩
  rw [← hθ] at hθ0 hθ1 ⊢
  have hD : 0 < (1 + θ) / (1 - θ) := div_pos (by linarith) (by linarith)
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = (1 + θ) / (1 - θ) := ⟨_, rfl⟩
  rw [← hDdef] at hD ⊢
  have hlogθ : Real.log θ = -lam := by rw [hθ, Real.log_exp]
  have univ_ex : ∀ ω, ∃ M : ℕ, ∀ i, (X ω i).natAbs ≤ M := fun ω =>
    ⟨Finset.univ.sup fun i => (X ω i).natAbs, fun i => Finset.le_sup (f := fun i => (X ω i).natAbs)
      (Finset.mem_univ i)⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ ω i, (X ω i).natAbs ≤ M :=
    ⟨Finset.univ.sup fun ω => Classical.choose (univ_ex ω), fun ω i =>
      (Classical.choose_spec (univ_ex ω) i).trans
        (Finset.le_sup (f := fun ω => Classical.choose (univ_ex ω)) (Finset.mem_univ ω))⟩
  let B := Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(M : ℤ)) M)
  let q : (Fin N → ℤ) → ℝ := fun x => (D⁻¹) ^ N * θ ^ l1 x
  have hq0 : ∀ x, 0 ≤ q x := fun x =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) _) (pow_nonneg hθ0.le _)
  have hq1 : ∑ x ∈ B, q x ≤ 1 := by
    show ∑ x ∈ B, (D⁻¹) ^ N * θ ^ l1 x ≤ 1
    rw [← Finset.mul_sum]
    calc (D⁻¹) ^ N * ∑ x ∈ B, θ ^ l1 x ≤ (D⁻¹) ^ N * D ^ N :=
          mul_le_mul_of_nonneg_left (by rw [hDdef]; exact sum_box_l1 N M θ hθ0.le hθ1)
            (pow_nonneg (inv_nonneg.mpr hD.le) _)
      _ = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hD.ne', one_pow]
  have hpos : ∀ ω, 0 < P.p ω → 0 < q (X ω) := fun ω _ =>
    mul_pos (pow_pos (inv_pos.mpr hD) _) (pow_pos hθ0 _)
  have h := P.gibbs X q B (fun ω => mem_box (hM ω)) hq0 hq1 hpos
  have hlogq : ∀ x, -Real.log (q x) = N * Real.log D + lam * (l1 x : ℝ) := by
    intro x
    show -Real.log ((D⁻¹) ^ N * θ ^ l1 x) = _
    rw [Real.log_mul (pow_pos (inv_pos.mpr hD) _).ne' (pow_pos hθ0 _).ne', Real.log_pow,
      Real.log_pow, Real.log_inv, hlogθ]
    ring
  refine h.trans (le_of_eq ?_)
  have : P.expect (fun ω => -Real.log (q (X ω))) =
      P.expect (fun ω => N * Real.log D + lam * (l1 (X ω) : ℝ)) := by
    unfold expect
    exact Finset.sum_congr rfl fun ω _ => by simp only [hlogq]
  rw [this, P.expect_affine]
  ring

end FinProb

/-- **`ℓ¹` count.** At most `exp(λ s) ((1+e^{-λ})/(1-e^{-λ}))^N` integer vectors have `‖x‖₁ ≤ s`. -/
theorem log_card_l1_le {N : ℕ} (A : Finset (Fin N → ℤ)) (s : ℝ)
    (hA : ∀ x ∈ A, (l1 x : ℝ) ≤ s) (hne : A.Nonempty) (lam : ℝ) (hlam : 0 < lam) :
    Real.log A.card ≤ lam * s +
      N * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) := by
  have hθ0 : 0 < Real.exp (-lam) := Real.exp_pos _
  have hθ1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨M, hM⟩ := exists_box A
  have hsub : A ⊆ Fintype.piFinset (fun _ : Fin N => Finset.Icc (-(M : ℤ)) M) :=
    fun x hx => mem_box (hM x hx)
  have hsum : ∑ x ∈ A, Real.exp (-lam) ^ l1 x ≤ ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) ^ N :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => pow_nonneg hθ0.le _).trans
      (sum_box_l1 N M _ hθ0.le hθ1)
  have hlow : ∀ x ∈ A, Real.exp (-(lam * s)) ≤ Real.exp (-lam) ^ l1 x := by
    intro x hx
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h1 := hA x hx
    nlinarith [mul_le_mul_of_nonneg_left h1 hlam.le]
  have hcard : (A.card : ℝ) * Real.exp (-(lam * s)) ≤
      ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) ^ N := by
    calc (A.card : ℝ) * Real.exp (-(lam * s)) = ∑ _x ∈ A, Real.exp (-(lam * s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ A, Real.exp (-lam) ^ l1 x := Finset.sum_le_sum hlow
      _ ≤ _ := hsum
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hne.card_pos
  have hD : 0 < (1 + Real.exp (-lam)) / (1 - Real.exp (-lam)) := div_pos (by linarith) (by linarith)
  have h2 := Real.log_le_log (mul_pos hc (Real.exp_pos _)) hcard
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow] at h2
  linarith

/-- The explicit `ℓ¹` count: `log #{x : ‖x‖₁ ≤ s} ≤ s log(3eN/s)` for `0 < s ≤ N`. -/
theorem log_card_l1_explicit {N : ℕ} (A : Finset (Fin N → ℤ)) (s : ℝ)
    (hA : ∀ x ∈ A, (l1 x : ℝ) ≤ s) (hne : A.Nonempty) (hs0 : 0 < s) (hsN : s ≤ N) :
    Real.log A.card ≤ s * Real.log (3 * Real.exp 1 * N / s) := by
  have hN : (0 : ℝ) < N := lt_of_lt_of_le hs0 hsN
  have hr : (1 : ℝ) < (2 * N + s) / s := by
    rw [lt_div_iff₀ hs0]; linarith
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = Real.log ((2 * N + s) / s) := ⟨_, rfl⟩
  have hlam0 : 0 < lam := by rw [hlam]; exact Real.log_pos hr
  have hexp : Real.exp (-lam) = s / (2 * N + s) := by
    rw [hlam, Real.exp_neg, Real.exp_log (div_pos (by linarith) hs0)]
    rw [inv_div]
  have h := log_card_l1_le A s hA hne lam hlam0
  rw [hexp] at h
  have hne1 : (2 * (N : ℝ) + s) ≠ 0 := by linarith
  have hne2 : (N : ℝ) ≠ 0 := hN.ne'
  have hD : (1 + s / (2 * N + s)) / (1 - s / (2 * N + s)) = (N + s) / N := by
    have e1 : 1 + s / (2 * (N : ℝ) + s) = (2 * N + 2 * s) / (2 * N + s) := by
      rw [eq_div_iff hne1, add_mul, div_mul_cancel₀ _ hne1]; ring
    have e2 : 1 - s / (2 * (N : ℝ) + s) = (2 * N) / (2 * N + s) := by
      rw [eq_div_iff hne1, sub_mul, div_mul_cancel₀ _ hne1]; ring
    rw [e1, e2, div_div_div_cancel_right₀ hne1, div_eq_div_iff (mul_ne_zero two_ne_zero hne2) hne2]
    ring
  rw [hD] at h
  have hlogD : Real.log (((N : ℝ) + s) / N) ≤ s / N := by
    have := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < (N : ℝ) + s) hN)
    have e : ((N : ℝ) + s) / N - 1 = s / N := by
      rw [sub_eq_iff_eq_add, add_div, div_self hne2]; ring
    linarith
  have h3 : (N : ℝ) * Real.log (((N : ℝ) + s) / N) ≤ s := by
    have := mul_le_mul_of_nonneg_left hlogD hN.le
    have e : (N : ℝ) * (s / N) = s := by field_simp
    linarith
  have h4 : lam ≤ Real.log (3 * N / s) := by
    rw [hlam]
    apply Real.log_le_log (div_pos (by linarith) hs0)
    exact div_le_div_of_nonneg_right (by linarith) hs0.le
  have h5 : Real.log (3 * Real.exp 1 * N / s) = 1 + Real.log (3 * N / s) := by
    rw [show 3 * Real.exp 1 * (N : ℝ) / s = Real.exp 1 * (3 * N / s) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos (by linarith) hs0).ne', Real.log_exp]
  rw [h5]
  nlinarith [mul_le_mul_of_nonneg_right h4 hs0.le]

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- **Entropy of a random subset**: if `𝔼|E| ≤ s ≤ m/2` then `H(E) ≤ s log(em/s)`. -/
theorem ent_subset_le {m : ℕ} (E : Ω → Finset (Fin m)) (s : ℝ) (hs0 : 0 < s) (hsm : s ≤ m / 2)
    (hE : P.expect (fun ω => ((E ω).card : ℝ)) ≤ s) :
    P.ent E ≤ s * Real.log (Real.exp 1 * m / s) := by
  have hm : (0 : ℝ) < m := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = s / m := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ≤ 1 / 2 := by
    rw [hρ, div_le_iff₀ hm]; linarith
  have hρ1 : 0 < 1 - ρ := by linarith
  let q : Finset (Fin m) → ℝ := fun S => ρ ^ S.card * (1 - ρ) ^ (m - S.card)
  have hq0 : ∀ S, 0 ≤ q S := fun S => mul_nonneg (pow_nonneg hρ0.le _) (pow_nonneg hρ1.le _)
  have hq1 : ∑ S ∈ (Finset.univ : Finset (Finset (Fin m))), q S ≤ 1 := by
    have := Fin.sum_pow_mul_eq_add_pow (n := m) ρ (1 - ρ)
    show ∑ S : Finset (Fin m), ρ ^ S.card * (1 - ρ) ^ (m - S.card) ≤ 1
    rw [this]
    simp
  have hpos : ∀ ω, 0 < P.p ω → 0 < q (E ω) := fun ω _ =>
    mul_pos (pow_pos hρ0 _) (pow_pos hρ1 _)
  have h := P.gibbs E q Finset.univ (fun ω => Finset.mem_univ _) hq0 hq1 hpos
  have hlogq : ∀ S : Finset (Fin m), -Real.log (q S) =
      m * (-Real.log (1 - ρ)) + (Real.log (1 - ρ) - Real.log ρ) * (S.card : ℝ) := by
    intro S
    have hc : S.card ≤ m := by simpa using Finset.card_le_univ S
    show -Real.log (ρ ^ S.card * (1 - ρ) ^ (m - S.card)) = _
    rw [Real.log_mul (pow_pos hρ0 _).ne' (pow_pos hρ1 _).ne', Real.log_pow, Real.log_pow,
      Nat.cast_sub hc]
    ring
  have e : P.expect (fun ω => -Real.log (q (E ω))) =
      m * (-Real.log (1 - ρ)) + (Real.log (1 - ρ) - Real.log ρ) *
        P.expect (fun ω => ((E ω).card : ℝ)) := by
    have : P.expect (fun ω => -Real.log (q (E ω))) =
        P.expect (fun ω => m * (-Real.log (1 - ρ)) + (Real.log (1 - ρ) - Real.log ρ) *
          ((E ω).card : ℝ)) := by
      unfold expect
      exact Finset.sum_congr rfl fun ω _ => by simp only [hlogq]
    rw [this, P.expect_affine]
  have hab : 0 ≤ Real.log (1 - ρ) - Real.log ρ := by
    have := Real.log_le_log hρ0 (show ρ ≤ 1 - ρ by linarith)
    linarith
  have h1 : P.ent E ≤ m * (-Real.log (1 - ρ)) + (Real.log (1 - ρ) - Real.log ρ) * s := by
    calc P.ent E ≤ _ := h
      _ = _ := e
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hE hab
        linarith
  have hρm : ρ * m = s := by rw [hρ]; field_simp
  have hb : (m - s) * (-Real.log (1 - ρ)) ≤ s := by
    have hx := Real.log_le_sub_one_of_pos (inv_pos.mpr hρ1)
    rw [Real.log_inv] at hx
    have hmul : (1 - ρ) * (-Real.log (1 - ρ)) ≤ (1 - ρ) * ((1 - ρ)⁻¹ - 1) :=
      mul_le_mul_of_nonneg_left hx hρ1.le
    have e1 : (1 - ρ) * ((1 - ρ)⁻¹ - 1) = ρ := by
      rw [mul_sub, mul_inv_cancel₀ hρ1.ne']; ring
    have e2 : ((m : ℝ) - s) * (-Real.log (1 - ρ)) = m * ((1 - ρ) * (-Real.log (1 - ρ))) := by
      rw [← hρm]; ring
    rw [e2]
    have := mul_le_mul_of_nonneg_left (hmul.trans (le_of_eq e1)) hm.le
    linarith
  have hlogR : Real.log (Real.exp 1 * m / s) = 1 - Real.log ρ := by
    rw [show Real.exp 1 * (m : ℝ) / s = Real.exp 1 * ρ⁻¹ by rw [hρ, inv_div]; ring,
      Real.log_mul (Real.exp_pos 1).ne' (inv_pos.mpr hρ0).ne', Real.log_exp, Real.log_inv]
    ring
  rw [hlogR]
  nlinarith

end FinProb

end Entropy
end LocalCount.Level
