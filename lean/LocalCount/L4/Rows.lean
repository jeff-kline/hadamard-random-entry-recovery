import LocalCount.L4.RowsCore
import LocalCount.L4.OLMono
import LocalCount.L4.OneLevelHyp
import LocalCount.L4.Contracts
import LocalCount.L4.Asympt

/-!
# Theorem 4.1 (row bound), conditional on the one-level inequality

`rows_of_lattice : OneLevelStatement L → ∃ B, 1 ≤ B ∧ RowsBound B`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

lemma XD_aux {C δ T : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hT : (2 * C / δ + 1) ^ 3 ≤ T) :
    C * (T ^ (-((1 : ℝ) / 3)) / δ) ≤ 1 / 2 := by
  have hq1 : 1 ≤ 2 * C / δ + 1 := by
    have : 0 ≤ 2 * C / δ := by positivity
    linarith
  have hq0 : 0 < 2 * C / δ + 1 := by linarith
  have hW1 : 1 ≤ (2 * C / δ + 1) ^ 3 := one_le_pow₀ hq1
  have hT0 : 0 < T := by linarith
  have h1 : 2 * C / δ + 1 ≤ T ^ ((1 : ℝ) / 3) := by
    have h2 : ((2 * C / δ + 1) ^ 3) ^ ((1 : ℝ) / 3) ≤ T ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hT (by norm_num)
    have h3 : ((2 * C / δ + 1) ^ 3) ^ ((1 : ℝ) / 3) = 2 * C / δ + 1 := by
      have := Real.pow_rpow_inv_natCast hq0.le (n := 3) (by norm_num)
      have e : ((3 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 3 := by norm_num
      rw [e] at this
      exact this
    linarith
  have h4 : T ^ (-((1 : ℝ) / 3)) ≤ (2 * C / δ + 1)⁻¹ := by
    rw [Real.rpow_neg hT0.le]
    exact inv_anti₀ hq0 h1
  have h5 : C * (T ^ (-((1 : ℝ) / 3)) / δ) ≤ C * ((2 * C / δ + 1)⁻¹ / δ) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hδ.le) hC
  refine le_trans h5 ?_
  have e : C * ((2 * C / δ + 1)⁻¹ / δ) = C / (2 * C + δ) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

lemma exists_consts (a₀ C₂ : ℝ) (hC : 0 ≤ C₂) :
    ∃ D K : ℝ, a₀ ≤ D ∧ 4 ≤ D ∧
      (∀ T : ℝ, D ≤ T →
        C₂ * (T ^ (-((1 : ℝ) / 3)) / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))) ≤ 1 / 2) ∧
      2 * D + 3 ≤ K ∧
      1 + c1 * (D + 6) / 2 + 2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) ≤ K := by
  have hδ : 0 < 1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have : (3 / 4 : ℝ) ^ ((1 : ℝ) / 3) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  refine ⟨max (max a₀ 4) ((2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) + 1) ^ 3),
    max (2 * max (max a₀ 4) ((2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) + 1) ^ 3) + 3)
      (1 + c1 * (max (max a₀ 4) ((2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3)) + 1) ^ 3) + 6) / 2 +
        2 * C₂ / (1 - (3 / 4 : ℝ) ^ ((1 : ℝ) / 3))), ?_, ?_, ?_, le_max_left _ _, le_max_right _ _⟩
  · exact le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  · exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  · intro T hT
    exact XD_aux hC hδ (le_trans (le_max_right _ _) hT)

/-- Eventual numerical conditions on `m`. -/
lemma eventual_conds (Cn : ℝ) :
    ∃ M : ℕ, 3 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      1 ≤ Real.log m ∧ 6 * Real.log m ^ 3 ≤ (m : ℝ) ^ ((9 : ℝ) / 10) ∧
      Real.log m ≤ (⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ : ℝ) ∧
      12 * Real.log m ^ 2 ≤ (m : ℝ) ^ ((9 : ℝ) / 10) ∧
      324 * max 0 Cn * Real.log m ^ 5 ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
  obtain ⟨M1, hM1, h1⟩ := log_pow_le_rpow 6 ((9 : ℝ) / 10) 3 (by norm_num)
  obtain ⟨M2, hM2, h2⟩ := log_pow_le_rpow 2 ((1 : ℝ) / 10) 1 (by norm_num)
  obtain ⟨M3, hM3, h3⟩ := log_pow_le_rpow 12 ((9 : ℝ) / 10) 2 (by norm_num)
  obtain ⟨M4, hM4, h4⟩ := log_pow_le_rpow (324 * max 0 Cn) ((1 : ℝ) / 2) 5 (by norm_num)
  refine ⟨⌈max (max M1 M2) (max (max M3 M4) 3)⌉₊, ?_, fun m hm => ?_⟩
  · have : (3 : ℝ) ≤ max (max M1 M2) (max (max M3 M4) 3) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    have h := Nat.le_ceil (max (max M1 M2) (max (max M3 M4) 3))
    have : (3 : ℝ) ≤ (⌈max (max M1 M2) (max (max M3 M4) 3)⌉₊ : ℝ) := le_trans this h
    exact_mod_cast this
  · have hmM : max (max M1 M2) (max (max M3 M4) 3) ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hm)
    have hm1 : M1 ≤ (m : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hmM
    have hm2 : M2 ≤ (m : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hmM
    have hm3 : M3 ≤ (m : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hmM
    have hm4 : M4 ≤ (m : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hmM
    have hm33 : (3 : ℝ) ≤ m :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmM
    have hm0 : (0 : ℝ) < m := by linarith
    refine ⟨?_, h1 m hm1, ?_, h3 m hm3, h4 m hm4⟩
    · rw [Real.le_log_iff_exp_le hm0]
      have := Real.exp_one_lt_d9
      linarith
    · have hl : 1 ≤ Real.log m := by
        rw [Real.le_log_iff_exp_le hm0]
        have := Real.exp_one_lt_d9
        linarith
      have hy : 2 * Real.log m ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := by
        have := h2 m hm2
        simpa using this
      have hy1 : (1 : ℝ) ≤ (m : ℝ) ^ ((1 : ℝ) / 10) := by linarith
      have := half_le_floor hy1
      linarith

/-- The large-`u` range. -/
lemma rows_large (L : LatticeFacts) {a₀ C₂ : ℝ} (ha0 : 0 < a₀) (hOL : OLBody L a₀ C₂) :
    ∃ M : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ {m t : ℕ} (P : RowProblem m t), M ≤ m →
      (m : ℝ) ^ ((9 : ℝ) / 10) ≤ P.u → P.u ≤ m →
      ∀ F : Finset (Fin t → IVec m), (∀ A ∈ F, IsRealization P A) →
        logc F ≤ B * ((m : ℝ) * P.u / Real.log m) := by
  have hOL' := OLBody_max L ha0 hOL
  have hC0 : 0 ≤ max C₂ 0 := le_max_right _ _
  obtain ⟨D, K, hDa, hD4, hXD, hK1, hK2⟩ := exists_consts a₀ (max C₂ 0) hC0
  obtain ⟨M, hM3, hM⟩ := eventual_conds L.Cnu
  refine ⟨max M L.m0, (max C₂ 0) * (2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4)) +
        8 * K * (42 + (max C₂ 0) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) + 2 * K + 1, ?_, ?_⟩
  · have hκ := kappa_pos
    have hK0 : 0 < K := by linarith
    have hD0 : 0 < D := by linarith
    have h1 : 0 ≤ 2 * K / ((1 - (3 / 4 : ℝ) ^ (4 : ℝ)) * D ^ 4) :=
      div_nonneg (by linarith) (mul_nonneg hκ.le (by positivity))
    have h2 : 0 ≤ (max C₂ 0) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ)) := div_nonneg hC0 hκ.le
    have h3 := mul_nonneg hC0 h1
    have h4 : 0 ≤ 8 * K * (42 + (max C₂ 0) / (1 - (3 / 4 : ℝ) ^ (4 : ℝ))) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  · intro m t P hmM hu9 hum F hreal
    have hmM' : M ≤ m := le_trans (le_max_left _ _) hmM
    have hm0 : L.m0 ≤ m := le_trans (le_max_right _ _) hmM
    obtain ⟨hl1, hE1, hfl, hE2, hE3⟩ := hM m hmM'
    have hm3 : 3 ≤ m := le_trans hM3 hmM'
    have hm2 : 2 ≤ m := by omega
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
    have hlogm : 0 < Real.log m := by linarith
    have hE : 6 * Real.log m ^ 3 ≤ P.u := le_trans hE1 hu9
    refine rows_core L hOL' hC0 hDa hD4 hXD hK1 hK2 P hm0 hm2 hl1 hu9 hum hE ?_ hfl F hreal
    -- the dense-sum smallness condition
    have ht : (t : ℝ) ≤ m := by exact_mod_cast P.t_le_m
    have h3m : Real.log (3 * m) ≤ 3 * Real.log m := by
      rw [Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < m).ne']
      have := log_three_le_two
      linarith
    have hlt : Real.log (2 * t + 2) ≤ 3 * Real.log m := by
      refine le_trans (Real.log_le_log (by positivity) ?_) h3m
      linarith
    have hlog30 : 0 ≤ Real.log (3 * m) := Real.log_nonneg (by linarith)
    set Cν : ℝ := max 0 L.Cnu with hCν
    have hCν0 : 0 ≤ Cν := le_max_left _ _
    have hm25 : 0 ≤ (m : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_nonneg (by linarith) _
    have hν : Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4 ≤
        81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4 := by
      have h4 : Real.log (3 * m) ^ 4 ≤ (3 * Real.log m) ^ 4 :=
        pow_le_pow_left₀ hlog30 h3m 4
      have : (3 * Real.log m) ^ 4 = 81 * Real.log m ^ 4 := by ring
      rw [this] at h4
      have hh : 0 ≤ Cν * (m : ℝ) ^ ((2 : ℝ) / 5) := mul_nonneg hCν0 hm25
      calc Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4
          ≤ Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * (81 * Real.log m ^ 4) :=
            mul_le_mul_of_nonneg_left h4 hh
        _ = 81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4 := by ring
    have hprod : (m : ℝ) ^ ((2 : ℝ) / 5) * (m : ℝ) ^ ((1 : ℝ) / 2) = (m : ℝ) ^ ((9 : ℝ) / 10) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have hnum : 2 * Real.log m * (Real.log (2 * t + 2) + Cν * (m : ℝ) ^ ((2 : ℝ) / 5) *
        Real.log (3 * m) ^ 4) ≤ (m : ℝ) ^ ((9 : ℝ) / 10) := by
      have hA : 2 * Real.log m * (3 * Real.log m) ≤ (m : ℝ) ^ ((9 : ℝ) / 10) / 2 := by
        have e : 2 * Real.log m * (3 * Real.log m) = 6 * Real.log m ^ 2 := by ring
        linarith
      have hB : 2 * Real.log m * (81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4) ≤
          (m : ℝ) ^ ((9 : ℝ) / 10) / 2 := by
        have hh := mul_le_mul_of_nonneg_left hE3 hm25
        rw [hprod] at hh
        have e : 2 * Real.log m * (81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4) =
            ((m : ℝ) ^ ((2 : ℝ) / 5) * (324 * Cν * Real.log m ^ 5)) / 2 := by ring
        linarith
      have h5 : Real.log (2 * t + 2) + Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log (3 * m) ^ 4 ≤
          3 * Real.log m + 81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4 := by linarith
      have h6 := mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ 2 * Real.log m)
      have e2 : 2 * Real.log m * (3 * Real.log m + 81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) *
          Real.log m ^ 4) = 2 * Real.log m * (3 * Real.log m) +
          2 * Real.log m * (81 * Cν * (m : ℝ) ^ ((2 : ℝ) / 5) * Real.log m ^ 4) := by ring
      linarith
    have hu0 : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
    rw [div_le_div_iff₀ hu0 (by linarith)]
    linarith [hnum, hu9]

lemma bounded_range (P : RowProblem m t) (hum : P.u ≤ m) {M : ℕ} (hmM : m < M)
    (F : Finset (Fin t → IVec m)) (hreal : ∀ A ∈ F, IsRealization P A) :
    logc F ≤ (M : ℝ) ^ 2 * Real.log (3 * Real.exp 1 * M) := by
  have h1 := rows_init_bound P hum F hreal
  have hu1 : (1 : ℝ) ≤ P.u := by exact_mod_cast P.one_le_u
  have hum' : (P.u : ℝ) ≤ m := by exact_mod_cast hum
  have hmM' : (m : ℝ) ≤ M := by exact_mod_cast hmM.le
  have hm1 : (1 : ℝ) ≤ m := by
    have := P.two_le_m
    exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hu0 : (0 : ℝ) < P.u := by linarith
  have hpos : 0 < 3 * Real.exp 1 * (m : ℝ) / P.u := by positivity
  have hle : 3 * Real.exp 1 * (m : ℝ) / P.u ≤ 3 * Real.exp 1 * M := by
    calc 3 * Real.exp 1 * (m : ℝ) / P.u ≤ 3 * Real.exp 1 * m :=
          div_le_self (by positivity) hu1
      _ ≤ 3 * Real.exp 1 * M := by
          apply mul_le_mul_of_nonneg_left hmM' (by positivity)
  have hlg := Real.log_le_log hpos hle
  have hlog0 : 0 ≤ Real.log (3 * Real.exp 1 * (m : ℝ) / P.u) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hu0]
    have : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    have h3 : (1 : ℝ) ≤ 3 * Real.exp 1 := by linarith
    have := le_mul_of_one_le_left hm0.le h3
    linarith
  have hprod : (m : ℝ) * ((P.u : ℝ) * Real.log (3 * Real.exp 1 * (m : ℝ) / P.u)) ≤
      (M : ℝ) * ((M : ℝ) * Real.log (3 * Real.exp 1 * M)) := by
    apply mul_le_mul hmM' _ (by positivity) (by linarith)
    exact mul_le_mul (le_trans hum' hmM') hlg hlog0 (by linarith)
  refine le_trans h1 (le_trans hprod (le_of_eq ?_))
  ring

theorem rows_of_lattice (L : Level.LatticeFacts) (hOL : OneLevelStatement L) :
    ∃ B : ℝ, 1 ≤ B ∧ RowsBound B := by
  obtain ⟨a₀, C₂, ha3, hbody⟩ := (oneLevel_iff L).1 hOL
  have ha0 : 0 < a₀ := by linarith
  obtain ⟨M, B1, hB1, hlarge⟩ := rows_large L ha0 hbody
  obtain ⟨B2, hB2⟩ : ∃ B2 : ℝ, B2 = (M : ℝ) ^ 2 * Real.log (3 * Real.exp 1 * M) := ⟨_, rfl⟩
  refine ⟨max 23 (max B1 B2), le_trans (by norm_num) (le_max_left _ _), ?_⟩
  intro m t P hum F hreal
  have hlc : Real.log (max 1 (F.card : ℝ)) = logc F := rfl
  rw [hlc]
  have hm1 : (1 : ℝ) ≤ m := by
    have := P.two_le_m
    exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hu0 : (0 : ℝ) ≤ (m : ℝ) * P.u / Real.log m := by positivity
  have hp39 : (1 : ℝ) ≤ (m : ℝ) ^ ((39 : ℝ) / 20) := Real.one_le_rpow hm1 (by norm_num)
  have hB23 : 23 ≤ max 23 (max B1 B2) := le_max_left _ _
  have hB1' : B1 ≤ max 23 (max B1 B2) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hB2' : B2 ≤ max 23 (max B1 B2) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hBpos : 0 ≤ max 23 (max B1 B2) := by linarith
  by_cases hsmall : (P.u : ℝ) < (m : ℝ) ^ ((9 : ℝ) / 10)
  · have h1 := rows_small_u P hsmall F hreal
    have h2 : 23 * (m : ℝ) ^ ((39 : ℝ) / 20) ≤
        max 23 (max B1 B2) * ((m : ℝ) ^ ((39 : ℝ) / 20)) :=
      mul_le_mul_of_nonneg_right hB23 (by linarith)
    have h3 : max 23 (max B1 B2) * ((m : ℝ) ^ ((39 : ℝ) / 20)) ≤
        max 23 (max B1 B2) * ((m : ℝ) * P.u / Real.log m + (m : ℝ) ^ ((39 : ℝ) / 20)) :=
      mul_le_mul_of_nonneg_left (by linarith) hBpos
    linarith
  · push_neg at hsmall
    by_cases hbig : M ≤ m
    · have h1 := hlarge P hbig hsmall hum F hreal
      have h2 : B1 * ((m : ℝ) * P.u / Real.log m) ≤
          max 23 (max B1 B2) * ((m : ℝ) * P.u / Real.log m) :=
        mul_le_mul_of_nonneg_right hB1' hu0
      have h3 : max 23 (max B1 B2) * ((m : ℝ) * P.u / Real.log m) ≤
          max 23 (max B1 B2) * ((m : ℝ) * P.u / Real.log m + (m : ℝ) ^ ((39 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left (by linarith) hBpos
      linarith
    · push_neg at hbig
      have h1 := bounded_range P hum hbig F hreal
      rw [← hB2] at h1
      have h2 : B2 * 1 ≤ max 23 (max B1 B2) * ((m : ℝ) ^ ((39 : ℝ) / 20)) := by
        have := mul_le_mul_of_nonneg_left hp39 hBpos
        linarith
      have h3 : max 23 (max B1 B2) * ((m : ℝ) ^ ((39 : ℝ) / 20)) ≤
          max 23 (max B1 B2) * ((m : ℝ) * P.u / Real.log m + (m : ℝ) ^ ((39 : ℝ) / 20)) :=
        mul_le_mul_of_nonneg_left (by linarith) hBpos
      linarith

end LocalCount.L4
