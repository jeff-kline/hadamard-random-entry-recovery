import LocalCount.Level.CostM4

/-!
# Cost of `M7` and the correction bound (round 13: plan items E4, E3d)

`M7` sends the corrections `Y_i(j) - Ŷ_i(j)` at the pivots of `U'_i`. This file proves

* the tower identity for the conditional probabilities `q_j` (`m7_tower`) and the counting bound
  `∑_y ∑_j 1[y(j) ≠ 0] 1[q_j(y) < ρ] · log(1/ρ) ≤ |F| log |F|` (`m7_sum_small_le`);
* the one-draw bounds `𝔼 N · log(1/ρ) ≤ ∑_τ ν(τ) log |τ|` (`m7_expect_N_le`),
  `𝔼 A₁ ≤ s w` (`m7_expect_A1_le`);
* the pointwise error decomposition `‖msg7_i‖₁ ≤ A₁(ω_i) + B₂(ω, i)` (`m7_l1_msg7_le`),
  the independence bound `𝔼 B₂ ≤ δ w` (`m7_expect_B2_le`), and hence
  `𝔼 ∑_i ‖msg7_i‖₁ ≤ c (s + δ) w` (`m7_expect_l1_le`);
* the compression of the sparse correction vector to `n` slots per index (`m7cmp`) and
  `cost7`: `H(M7 | prefix) ≤ λ 𝔼‖X‖₁ + c n log((1+e^{-λ})/(1-e^{-λ}))`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-! ## The tower identity and the small-`q` count -/

lemma m7_den_pos {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n)
    (y : Fin n → ℤ) (hy : y ∈ F) :
    0 < ∑ y' ∈ F, if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) then (1 : ℝ) else 0 := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun y' => if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) then (1 : ℝ) else 0)
    (fun _ _ => by split_ifs <;> norm_num) hy)
  simp

lemma m7_qcond_nonneg {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n)
    (y : Fin n → ℤ) (hy : y ∈ F) : 0 ≤ qcond F S j y := by
  unfold qcond
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · exact (m7_den_pos F S j y hy).le

lemma m7_qcond_le_one {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n)
    (y : Fin n → ℤ) (hy : y ∈ F) : qcond F S j y ≤ 1 := by
  unfold qcond
  rw [div_le_one (m7_den_pos F S j y hy)]
  refine Finset.sum_le_sum fun y' _ => ?_
  split_ifs <;> first | (exfalso; tauto) | norm_num

/-- **Tower identity.** For `f` constant on the classes of the prefix equivalence,
`∑_y f(y) q_j(y) = ∑_y f(y) 1[y(j) ≠ 0]`. -/
theorem m7_tower {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n)
    (f : (Fin n → ℤ) → ℝ)
    (hf : ∀ y ∈ F, ∀ y' ∈ F, (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) → f y' = f y) :
    ∑ y ∈ F, f y * qcond F S j y = ∑ y ∈ F, f y * (if y j ≠ 0 then (1 : ℝ) else 0) := by
  obtain ⟨W, hW⟩ : ∃ W : (Fin n → ℤ) → (Fin n → ℤ) → ℝ, ∀ y y',
      W y y' = if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) then (1 : ℝ) else 0 :=
    ⟨fun y y' => if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) then (1 : ℝ) else 0,
      fun _ _ => rfl⟩
  have hq : ∀ y, qcond F S j y = (∑ y' ∈ F, W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) /
      (∑ y' ∈ F, W y y') := by
    intro y
    unfold qcond
    congr 1
    · refine Finset.sum_congr rfl fun y' _ => ?_
      rw [hW]
      by_cases hA : (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k)
      · by_cases hB : y' j ≠ 0
        · rw [if_pos (And.intro hA hB), if_pos hA, if_pos hB, one_mul]
        · have hAB : ¬ ((∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) ∧ y' j ≠ 0) :=
            fun h => hB h.2
          rw [if_neg hAB, if_neg hB, mul_zero]
      · have hAB : ¬ ((∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) ∧ y' j ≠ 0) :=
          fun h => hA h.1
        rw [if_neg hAB, if_neg hA, zero_mul]
    · refine Finset.sum_congr rfl fun y' _ => ?_
      rw [hW]
  have hden : ∀ y y', (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) →
      ∑ z ∈ F, W y' z = ∑ z ∈ F, W y z := by
    intro y y' h
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hW, hW]
    have e : (∀ k ∈ S, (k : ℕ) < j.val → z k = y' k) ↔
        (∀ k ∈ S, (k : ℕ) < j.val → z k = y k) := by
      constructor
      · intro hz k hk hkj
        rw [hz k hk hkj, h k hk hkj]
      · intro hz k hk hkj
        rw [hz k hk hkj, ← h k hk hkj]
    exact if_congr e rfl rfl
  have hpos : ∀ y ∈ F, 0 < ∑ z ∈ F, W y z := by
    intro y hy
    have e : ∑ z ∈ F, W y z =
        ∑ z ∈ F, if (∀ k ∈ S, (k : ℕ) < j.val → z k = y k) then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun z _ => hW y z
    rw [e]
    exact m7_den_pos F S j y hy
  have hterm : ∀ y' ∈ F, ∑ y ∈ F, (f y / (∑ z ∈ F, W y z)) *
      (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) = f y' * (if y' j ≠ 0 then (1 : ℝ) else 0) := by
    intro y' hy'
    have hD := hpos y' hy'
    have hD' : (∑ z ∈ F, W y' z) ≠ 0 := hD.ne'
    have h1 : ∀ y ∈ F, (f y / (∑ z ∈ F, W y z)) * (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) =
        (f y' / (∑ z ∈ F, W y' z)) * (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) := by
      intro y hy
      by_cases hA : (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k)
      · rw [hf y hy y' hy' hA, hden y y' hA]
      · have h0 : W y y' = 0 := by rw [hW, if_neg hA]
        rw [h0]
        simp
    have h2 : ∑ y ∈ F, W y y' = ∑ z ∈ F, W y' z := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [hW, hW]
      have e : (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) ↔
          (∀ k ∈ S, (k : ℕ) < j.val → y k = y' k) :=
        ⟨fun h k hk hkj => (h k hk hkj).symm, fun h k hk hkj => (h k hk hkj).symm⟩
      exact if_congr e rfl rfl
    calc ∑ y ∈ F, (f y / (∑ z ∈ F, W y z)) * (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0))
        = ∑ y ∈ F, (f y' / (∑ z ∈ F, W y' z)) *
            (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) := Finset.sum_congr rfl h1
      _ = (f y' / (∑ z ∈ F, W y' z)) *
            ((∑ y ∈ F, W y y') * (if y' j ≠ 0 then (1 : ℝ) else 0)) := by
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = (f y' / (∑ z ∈ F, W y' z)) *
            ((∑ z ∈ F, W y' z) * (if y' j ≠ 0 then (1 : ℝ) else 0)) := by rw [h2]
      _ = f y' * (if y' j ≠ 0 then (1 : ℝ) else 0) *
            ((∑ z ∈ F, W y' z) * (∑ z ∈ F, W y' z)⁻¹) := by ring
      _ = f y' * (if y' j ≠ 0 then (1 : ℝ) else 0) := by
          rw [mul_inv_cancel₀ hD', mul_one]
  calc ∑ y ∈ F, f y * qcond F S j y
      = ∑ y ∈ F, ∑ y' ∈ F, (f y / (∑ z ∈ F, W y z)) *
          (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [hq y, ← Finset.mul_sum]
        ring
    _ = ∑ y' ∈ F, ∑ y ∈ F, (f y / (∑ z ∈ F, W y z)) *
          (W y y' * (if y' j ≠ 0 then (1 : ℝ) else 0)) := Finset.sum_comm
    _ = ∑ y' ∈ F, f y' * (if y' j ≠ 0 then (1 : ℝ) else 0) := Finset.sum_congr rfl hterm

/-- `𝔼 q_j = 𝔼 1[Y(j) ≠ 0]` for the uniform law on `F`, in sum form. -/
theorem m7_sum_qcond_eq {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n) :
    ∑ y ∈ F, qcond F S j y = ∑ y ∈ F, (if y j ≠ 0 then (1 : ℝ) else 0) := by
  have h : ∑ y ∈ F, (fun _ : Fin n → ℤ => (1 : ℝ)) y * qcond F S j y =
      ∑ y ∈ F, (fun _ : Fin n → ℤ => (1 : ℝ)) y * (if y j ≠ 0 then (1 : ℝ) else 0) :=
    m7_tower F S j (fun _ => (1 : ℝ)) (fun _ _ _ _ _ => rfl)
  simpa only [one_mul] using h

/-- **The count of small `q`.** `∑_y ∑_{j ∈ S} 1[y(j) ≠ 0] 1[q_j(y) < ρ] · log(1/ρ) ≤ |F| log |F|`. -/
theorem m7_sum_small_le {n : ℕ} (F : Finset (Fin n → ℤ)) (hF : F.Nonempty) (S : Finset (Fin n))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (∑ y ∈ F, ∑ j ∈ S, (if y j ≠ 0 then (1 : ℝ) else 0) *
        (if qcond F S j y < ρ then (1 : ℝ) else 0)) * Real.log (1 / ρ) ≤
      F.card * Real.log F.card := by
  have hΛ : 0 < Real.log (1 / ρ) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have h1 : ∀ j ∈ S, ∑ y ∈ F, (if y j ≠ 0 then (1 : ℝ) else 0) *
      (if qcond F S j y < ρ then (1 : ℝ) else 0) =
      ∑ y ∈ F, (if qcond F S j y < ρ then (1 : ℝ) else 0) * qcond F S j y := by
    intro j _
    have ht : ∑ y ∈ F, (if qcond F S j y < ρ then (1 : ℝ) else 0) * qcond F S j y =
        ∑ y ∈ F, (if qcond F S j y < ρ then (1 : ℝ) else 0) *
          (if y j ≠ 0 then (1 : ℝ) else 0) :=
      m7_tower F S j (fun y => if qcond F S j y < ρ then (1 : ℝ) else 0) (by
        intro y _ y' _ h
        show (if qcond F S j y' < ρ then (1 : ℝ) else 0) =
          if qcond F S j y < ρ then (1 : ℝ) else 0
        rw [qcond_congr F S j y' y h])
    rw [ht]
    exact Finset.sum_congr rfl fun y _ => mul_comm _ _
  have h2 : ∀ j ∈ S, ∀ y ∈ F, (if qcond F S j y < ρ then (1 : ℝ) else 0) * qcond F S j y *
      Real.log (1 / ρ) ≤ hb (qcond F S j y) := by
    intro j _ y hy
    have hq0 := m7_qcond_nonneg F S j y hy
    have hq1 := m7_qcond_le_one F S j y hy
    by_cases hlt : qcond F S j y < ρ
    · rw [if_pos hlt, one_mul]
      exact hb_ge_log hq0 hlt.le hρ0 hρ1.le
    · rw [if_neg hlt, zero_mul, zero_mul]
      exact hb_nonneg hq0 hq1
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have hswap : ∑ y ∈ F, ∑ j ∈ S, (if y j ≠ 0 then (1 : ℝ) else 0) *
        (if qcond F S j y < ρ then (1 : ℝ) else 0) =
      ∑ j ∈ S, ∑ y ∈ F, (if y j ≠ 0 then (1 : ℝ) else 0) *
        (if qcond F S j y < ρ then (1 : ℝ) else 0) := Finset.sum_comm
  rw [hswap, Finset.sum_mul]
  calc ∑ j ∈ S, (∑ y ∈ F, (if y j ≠ 0 then (1 : ℝ) else 0) *
          (if qcond F S j y < ρ then (1 : ℝ) else 0)) * Real.log (1 / ρ)
      = ∑ j ∈ S, ∑ y ∈ F, (if qcond F S j y < ρ then (1 : ℝ) else 0) * qcond F S j y *
          Real.log (1 / ρ) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [h1 j hj, Finset.sum_mul]
    _ ≤ ∑ j ∈ S, ∑ y ∈ F, hb (qcond F S j y) :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun y hy => h2 j hj y hy
    _ = F.card * ∑ j ∈ S, (∑ y ∈ F, hb (qcond F S j y)) / F.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
    _ ≤ F.card * Real.log F.card :=
        mul_le_mul_of_nonneg_left (chain_uniform F hF S) (Nat.cast_nonneg _)

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

lemma m7_expect_add (f g : Ω → ℝ) :
    P.expect (fun ω => f ω + g ω) = P.expect f + P.expect g := by
  unfold expect
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma m7_expect_nonneg (f : Ω → ℝ) (h : ∀ ω, 0 ≤ f ω) : 0 ≤ P.expect f := by
  unfold expect
  exact Finset.sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

end FinProb

end Entropy

/-! ## The `ℓ¹` of the sparse correction vector, compressed to `n` slots -/

namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-- Compression of a vector supported on `P` to `n` slots: its values at the elements of `P`, in
increasing order. -/
def m7cmp (P : Finset (Fin m)) (n : ℕ) (v : Fin m → ℤ) : Fin n → ℤ :=
  fun r => if h : r.val < P.card then v (P.orderEmbOfFin rfl ⟨r.val, h⟩) else 0

lemma m7cmp_zero (P : Finset (Fin m)) (n : ℕ) : m7cmp P n (0 : Fin m → ℤ) = 0 := by
  funext r
  simp only [m7cmp]
  split_ifs <;> rfl

lemma m7cmp_inj {P : Finset (Fin m)} {n : ℕ} (hn : P.card ≤ n) {v v' : Fin m → ℤ}
    (hv : ∀ j, j ∉ P → v j = 0) (hv' : ∀ j, j ∉ P → v' j = 0)
    (h : m7cmp P n v' = m7cmp P n v) : v' = v := by
  funext j
  by_cases hj : j ∈ P
  · have hr : j ∈ Set.range (P.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hj
    obtain ⟨r, hrj⟩ := hr
    have h2 := congrFun h ⟨r.val, lt_of_lt_of_le r.2 hn⟩
    have h1 : v' (P.orderEmbOfFin rfl r) = v (P.orderEmbOfFin rfl r) := by
      simpa [m7cmp] using h2
    rw [← hrj]
    exact h1
  · rw [hv' j hj, hv j hj]

lemma m7cmp_l1_le {P : Finset (Fin m)} {n : ℕ} (hn : P.card ≤ n) (v : Fin m → ℤ) :
    l1 (m7cmp P n v) ≤ l1 v := by
  have h1 : l1 (m7cmp P n v) = ∑ r ∈ Finset.range n,
      (if h : r < P.card then (v (P.orderEmbOfFin rfl ⟨r, h⟩)).natAbs else 0) := by
    simp only [l1, m7cmp]
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  have h2 : ∑ r ∈ Finset.range n,
      (if h : r < P.card then (v (P.orderEmbOfFin rfl ⟨r, h⟩)).natAbs else 0) =
      ∑ r ∈ Finset.range P.card,
      (if h : r < P.card then (v (P.orderEmbOfFin rfl ⟨r, h⟩)).natAbs else 0) := by
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr hn) ?_
    intro r _ hr
    have hr' : ¬ r < P.card := fun h => hr (Finset.mem_range.mpr h)
    rw [dif_neg hr']
  have h3 : ∑ r ∈ Finset.range P.card,
      (if h : r < P.card then (v (P.orderEmbOfFin rfl ⟨r, h⟩)).natAbs else 0) =
      ∑ r : Fin P.card, (v (P.orderEmbOfFin rfl r)).natAbs := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dif_pos r.2]
  have h4 : ∑ r : Fin P.card, (v (P.orderEmbOfFin rfl r)).natAbs = ∑ x ∈ P, (v x).natAbs := by
    have h5 : ∑ x ∈ (Finset.univ : Finset (Fin P.card)).image ⇑(P.orderEmbOfFin rfl),
        (v x).natAbs = ∑ r : Fin P.card, (v (P.orderEmbOfFin rfl r)).natAbs :=
      Finset.sum_image (fun a _ b _ hab => (P.orderEmbOfFin rfl).injective hab)
    rw [Finset.image_orderEmbOfFin_univ] at h5
    exact h5.symm
  have h6 : ∑ x ∈ P, (v x).natAbs ≤ ∑ x : Fin m, (v x).natAbs :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ P)
  rw [h1, h2, h3, h4]
  exact h6

/-! ## One-draw quantities -/

lemma m7_card_typeVals (τ : TypeT Zs k u) : (typeVals τ).card = τ.reps.card := by
  unfold typeVals
  exact Finset.card_image_of_injOn τ.inj

lemma m7_typeVals_nonempty (τ : TypeT Zs k u) : (typeVals τ).Nonempty := by
  unfold typeVals
  exact τ.nonempty.image _

lemma m7_Y0_mem (ω : Ω0 ν) : Y0 ω ∈ typeVals (T0 ω) := by
  unfold typeVals
  exact Finset.mem_image_of_mem _ (R0_mem ω)

/-- The expectation of a function of `(T, Y)` is the `ν`-average of the uniform averages. -/
theorem m7_expect_fib (ν : TypeDist Zs k u) (g : TypeT Zs k u → IVec m → ℝ) :
    (P0 ν).expect (fun ω => g (T0 ω) (Y0 ω)) =
      ∑ τ ∈ ν.supp, ν.wt τ * ((∑ y ∈ typeVals τ, g τ y) / (typeVals τ).card) := by
  unfold FinProb.expect
  rw [Fintype.sum_sigma]
  have h : ∀ τ : ↥ν.supp, ∑ ρ : ↥(τ.1.reps), ν.wt τ.1 / (τ.1.reps.card : ℝ) * g τ.1 ρ.1.val =
      ν.wt τ.1 * ((∑ y ∈ typeVals τ.1, g τ.1 y) / (typeVals τ.1).card) := by
    intro τ
    have hsum : ∑ y ∈ typeVals τ.1, g τ.1 y = ∑ ρ : ↥(τ.1.reps), g τ.1 ρ.1.val := by
      unfold typeVals
      rw [Finset.sum_image τ.1.inj]
      exact (Finset.sum_coe_sort τ.1.reps (fun ρ => g τ.1 ρ.val)).symm
    rw [hsum, m7_card_typeVals, ← Finset.mul_sum]
    ring
  calc _ = ∑ τ : ↥ν.supp, ν.wt τ.1 * ((∑ y ∈ typeVals τ.1, g τ.1 y) / (typeVals τ.1).card) :=
        Finset.sum_congr rfl (fun τ _ => h τ)
    _ = ∑ τ ∈ ν.supp, ν.wt τ * ((∑ y ∈ typeVals τ, g τ y) / (typeVals τ).card) :=
        Finset.sum_coe_sort ν.supp (fun τ => ν.wt τ * ((∑ y ∈ typeVals τ, g τ y) / (typeVals τ).card))

/-- `q_j` of one draw (the paper's `q_{ij}`), computed from the type and the earlier coordinates
outside `D`. -/
def m7Q (ν : TypeDist Zs k u) (D : Finset (Fin m)) (j : Fin m) (ω : Ω0 ν) : ℝ :=
  qcond (typeVals (T0 ω)) (Finset.univ \ D) j (Y0 ω)

/-- Counting function: `#{j ∉ D : y(j) ≠ 0, q_j(y) < ρ0}`, as a function of `(τ, y)`. -/
def m7gN (D : Finset (Fin m)) (ρ0 : ℝ) (τ : TypeT Zs k u) (y : IVec m) : ℝ :=
  ∑ j ∈ Finset.univ \ D, (if y j ≠ 0 then (1 : ℝ) else 0) *
    (if qcond (typeVals τ) (Finset.univ \ D) j y < ρ0 then (1 : ℝ) else 0)

/-- `N(ω) = #{j ∉ D : Y(j) ≠ 0, q_j < ρ0}`. -/
def m7N (ν : TypeDist Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) (ω : Ω0 ν) : ℝ :=
  ∑ j ∈ Finset.univ \ D, (if Y0 ω j ≠ 0 then (1 : ℝ) else 0) *
    (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0)

/-- **`𝔼 N · log(1/ρ0) ≤ ∑_τ ν(τ) log |τ|`** (the paper's `𝔼 N_i ≤ (8/a) 𝔼 H(Y_i | T_i)`). -/
theorem m7_expect_N_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hρ1 : ρ0 < 1) :
    (P0 ν).expect (m7N ν D ρ0) * Real.log (1 / ρ0) ≤
      ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) := by
  have e : (P0 ν).expect (m7N ν D ρ0) =
      (P0 ν).expect (fun ω => m7gN D ρ0 (T0 ω) (Y0 ω)) := rfl
  rw [e, m7_expect_fib ν (m7gN D ρ0), Finset.sum_mul]
  refine Finset.sum_le_sum fun τ _ => ?_
  have hF := m7_typeVals_nonempty τ
  have hsm : (∑ y ∈ typeVals τ, m7gN D ρ0 τ y) * Real.log (1 / ρ0) ≤
      (typeVals τ).card * Real.log (typeVals τ).card :=
    m7_sum_small_le (typeVals τ) hF (Finset.univ \ D) hρ0 hρ1
  have hpos : (0 : ℝ) < (typeVals τ).card := by exact_mod_cast hF.card_pos
  have h1 : ((∑ y ∈ typeVals τ, m7gN D ρ0 τ y) / (typeVals τ).card) * Real.log (1 / ρ0) ≤
      Real.log (typeVals τ).card := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    linarith
  calc ν.wt τ * ((∑ y ∈ typeVals τ, m7gN D ρ0 τ y) / (typeVals τ).card) * Real.log (1 / ρ0)
      = ν.wt τ * (((∑ y ∈ typeVals τ, m7gN D ρ0 τ y) / (typeVals τ).card) *
          Real.log (1 / ρ0)) := by ring
    _ ≤ ν.wt τ * Real.log (typeVals τ).card := mul_le_mul_of_nonneg_left h1 (ν.nonneg τ)
    _ = ν.wt τ * Real.log (τ.reps.card : ℝ) := by rw [m7_card_typeVals]

/-- `𝔼 q_j = p_j`. -/
theorem m7_expect_Q (ν : TypeDist Zs k u) (D : Finset (Fin m)) (j : Fin m) :
    (P0 ν).expect (m7Q ν D j) = pj ν j := by
  have h1 := m7_expect_fib ν (fun τ y => qcond (typeVals τ) (Finset.univ \ D) j y)
  have h2 := m7_expect_fib ν (fun (_ : TypeT Zs k u) y => if y j ≠ 0 then (1 : ℝ) else 0)
  have e1 : (P0 ν).expect (m7Q ν D j) = ∑ τ ∈ ν.supp, ν.wt τ *
      ((∑ y ∈ typeVals τ, qcond (typeVals τ) (Finset.univ \ D) j y) / (typeVals τ).card) := h1
  have e2 : pj ν j = ∑ τ ∈ ν.supp, ν.wt τ *
      ((∑ y ∈ typeVals τ, (if y j ≠ 0 then (1 : ℝ) else 0)) / (typeVals τ).card) := h2
  rw [e1, e2]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [m7_sum_qcond_eq]

/-- Markov: `ℙ(q_j ≥ ρ0) ≤ p_j / ρ0`. -/
theorem m7_expect_bj_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (j : Fin m) :
    (P0 ν).expect (fun ω => if m7Q ν D j ω < ρ0 then (0 : ℝ) else 1) ≤ pj ν j * (1 / ρ0) := by
  have h1 : ∀ ω : Ω0 ν, (if m7Q ν D j ω < ρ0 then (0 : ℝ) else 1) ≤ m7Q ν D j ω * (1 / ρ0) := by
    intro ω
    have hq0 : 0 ≤ m7Q ν D j ω := m7_qcond_nonneg _ _ _ _ (m7_Y0_mem ω)
    by_cases hq : m7Q ν D j ω < ρ0
    · rw [if_pos hq]
      exact mul_nonneg hq0 (one_div_pos.mpr hρ0).le
    · rw [if_neg hq]
      have h3 : ρ0 ≤ m7Q ν D j ω := not_lt.mp hq
      rw [mul_one_div, le_div_iff₀ hρ0]
      linarith
  calc _ ≤ (P0 ν).expect (fun ω => m7Q ν D j ω * (1 / ρ0)) := FinProb.expect_mono _ _ _ h1
    _ = (P0 ν).expect (m7Q ν D j) * (1 / ρ0) := FinProb.expect_mul_const _ _ _
    _ = pj ν j * (1 / ρ0) := by rw [m7_expect_Q]

/-! ### The first kind of error: `q < ρ0` -/

/-- `|y|` as a real number. -/
def m7ab (x : ℤ) : ℝ := ((x.natAbs : ℕ) : ℝ)

lemma m7ab_nonneg (x : ℤ) : 0 ≤ m7ab x := Nat.cast_nonneg _

lemma m7ab_sq (x : ℤ) : m7ab x ^ 2 = ((x ^ 2 : ℤ) : ℝ) := by
  unfold m7ab
  first
    | (simp [sq_abs]; done)
    | (rw [← Int.natAbs_sq]; push_cast; ring)
    | (rw [← Int.natAbs_sq]; push_cast; done)

/-- AM-GM, termwise: `|x| I ≤ (s x² I + 1[x ≠ 0] I / s) / 2`. -/
lemma m7_amgm (x : ℤ) {s I : ℝ} (hs : 0 < s) (hI : 0 ≤ I) :
    m7ab x * I ≤ (s * ((x ^ 2 : ℤ) : ℝ) * I + (if x ≠ 0 then (1 : ℝ) else 0) * I / s) / 2 := by
  by_cases hx : x = 0
  · subst hx
    simp [m7ab]
  · have hx' : x ≠ 0 := hx
    rw [if_pos hx']
    have hsq := m7ab_sq x
    have h4 : 2 * m7ab x ≤ s * m7ab x ^ 2 + 1 / s := by
      rw [← sub_nonneg]
      have e : s * m7ab x ^ 2 + 1 / s - 2 * m7ab x = (s * m7ab x - 1) ^ 2 / s := by
        first | (field_simp; ring) | field_simp
      rw [e]
      positivity
    have h5 := mul_le_mul_of_nonneg_right h4 hI
    have e2 : (s * m7ab x ^ 2 + 1 / s) * I = s * m7ab x ^ 2 * I + 1 * I / s := by ring
    rw [e2] at h5
    rw [← hsq]
    linarith

/-- `A₁(ω) = ∑_{j ∉ D} |Y(j)| 1[q_j < ρ0]`. -/
def m7A1 (ν : TypeDist Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) (ω : Ω0 ν) : ℝ :=
  ∑ j ∈ Finset.univ \ D, m7ab (Y0 ω j) * (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0)

lemma m7_A1_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) {s : ℝ} (hs : 0 < s)
    (ω : Ω0 ν) :
    m7A1 ν D ρ0 ω ≤ s / 2 * ((k : ℝ) * u) + 1 / (2 * s) * m7N ν D ρ0 ω := by
  have hI : ∀ j, 0 ≤ (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) := fun j => by
    split_ifs <;> norm_num
  have hI1 : ∀ j, (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) ≤ 1 := fun j => by
    split_ifs <;> norm_num
  have ha : ∀ j, 0 ≤ ((Y0 ω j ^ 2 : ℤ) : ℝ) := fun j => by
    exact_mod_cast sq_nonneg (Y0 ω j)
  have h1 : ∀ j ∈ Finset.univ \ D, m7ab (Y0 ω j) * (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) ≤
      s / 2 * ((Y0 ω j ^ 2 : ℤ) : ℝ) +
        1 / (2 * s) * ((if Y0 ω j ≠ 0 then (1 : ℝ) else 0) *
          (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0)) := by
    intro j _
    have h2 := m7_amgm (Y0 ω j) hs (hI j)
    have e : (s * ((Y0 ω j ^ 2 : ℤ) : ℝ) * (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) +
        (if Y0 ω j ≠ 0 then (1 : ℝ) else 0) * (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) / s) / 2 =
        s * ((Y0 ω j ^ 2 : ℤ) : ℝ) * (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0) / 2 +
          1 / (2 * s) * ((if Y0 ω j ≠ 0 then (1 : ℝ) else 0) *
            (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0)) := by ring
    rw [e] at h2
    have h6 : 0 ≤ s * ((Y0 ω j ^ 2 : ℤ) : ℝ) * (1 - (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0)) :=
      mul_nonneg (mul_nonneg hs.le (ha j)) (by linarith [hI1 j])
    nlinarith [h6, h2]
  have hsum : ∑ j ∈ Finset.univ \ D, ((Y0 ω j ^ 2 : ℤ) : ℝ) ≤ (k : ℝ) * u := by
    have h1' : ∑ j ∈ Finset.univ \ D, ((Y0 ω j ^ 2 : ℤ) : ℝ) ≤ ∑ j : Fin m, ((Y0 ω j ^ 2 : ℤ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ha j)
    have h2' : ∑ j : Fin m, ((Y0 ω j ^ 2 : ℤ) : ℝ) = (normSq (Y0 ω) : ℝ) := by
      rw [normSq, Int.cast_sum]
    have h3' : (normSq (Y0 ω) : ℝ) ≤ (k : ℝ) * u := by exact_mod_cast Y0_normSq_le ω
    linarith
  calc m7A1 ν D ρ0 ω ≤ ∑ j ∈ Finset.univ \ D, (s / 2 * ((Y0 ω j ^ 2 : ℤ) : ℝ) +
        1 / (2 * s) * ((if Y0 ω j ≠ 0 then (1 : ℝ) else 0) *
          (if m7Q ν D j ω < ρ0 then (1 : ℝ) else 0))) := Finset.sum_le_sum h1
    _ = s / 2 * ∑ j ∈ Finset.univ \ D, ((Y0 ω j ^ 2 : ℤ) : ℝ) + 1 / (2 * s) * m7N ν D ρ0 ω := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        unfold m7N
        rw [← Finset.mul_sum]
    _ ≤ s / 2 * ((k : ℝ) * u) + 1 / (2 * s) * m7N ν D ρ0 ω := by
        have := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ s / 2)
        linarith

/-- **`𝔼 A₁ ≤ s w`** when `∑_τ ν(τ) log|τ| ≤ log(1/ρ0) · w · s²` (the paper's
`𝔼[√N_i ‖Y_i‖] ≤ w √(8L/a)`, with `s ≥ √(8L/a)`). -/
theorem m7_expect_A1_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hρ1 : ρ0 < 1) {s : ℝ} (hs : 0 < s)
    (hLw : ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (1 / ρ0) * ((k : ℝ) * u) * s ^ 2) :
    (P0 ν).expect (m7A1 ν D ρ0) ≤ s * ((k : ℝ) * u) := by
  have hΛ : 0 < Real.log (1 / ρ0) := Real.log_pos ((one_lt_div hρ0).mpr hρ1)
  have hN := m7_expect_N_le ν D hρ0 hρ1
  have hN2 : (P0 ν).expect (m7N ν D ρ0) ≤ (k : ℝ) * u * s ^ 2 := by
    have h3 : (P0 ν).expect (m7N ν D ρ0) * Real.log (1 / ρ0) ≤
        ((k : ℝ) * u * s ^ 2) * Real.log (1 / ρ0) := by
      have h4 := hN.trans hLw
      calc _ ≤ Real.log (1 / ρ0) * ((k : ℝ) * u) * s ^ 2 := h4
        _ = ((k : ℝ) * u * s ^ 2) * Real.log (1 / ρ0) := by ring
    exact le_of_mul_le_mul_right h3 hΛ
  have h1 : (P0 ν).expect (m7A1 ν D ρ0) ≤
      (P0 ν).expect (fun ω => s / 2 * ((k : ℝ) * u) + 1 / (2 * s) * m7N ν D ρ0 ω) :=
    FinProb.expect_mono _ _ _ (m7_A1_le ν D ρ0 hs)
  rw [FinProb.expect_affine] at h1
  have h2 : 1 / (2 * s) * (P0 ν).expect (m7N ν D ρ0) ≤ 1 / (2 * s) * ((k : ℝ) * u * s ^ 2) :=
    mul_le_mul_of_nonneg_left hN2 (by positivity)
  have h3 : 1 / (2 * s) * ((k : ℝ) * u * s ^ 2) = s / 2 * ((k : ℝ) * u) := by
    field_simp
  linarith

/-! ### The second kind of error: `q ≥ ρ0` -/

/-- `B₂(ω, i) = ∑_{j ∉ D} 1[q_{ij} ≥ ρ0] ∑_{h ≠ i} |Y_h(j)|`. -/
def m7B2 (ν : TypeDist Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) (i : Fin c)
    (ω : Fin c → Ω0 ν) : ℝ :=
  ∑ j ∈ Finset.univ \ D, (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
    ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j)

/-- **`𝔼 B₂ ≤ δ w`** when `c p_j ≤ δ ρ0` for `j ∉ D` (the paper's `(c-1) p_j/ρ ≤ e^{-a/8}`). -/
theorem m7_expect_B2_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hdel : ∀ j, j ∉ D → (c : ℝ) * pj ν j ≤ δ * ρ0) (i : Fin c) :
    ((P0 ν).pi c).expect (fun ω => m7B2 ν D ρ0 i ω) ≤ δ * ((k : ℝ) * u) := by
  have hind : ∀ j : Fin m, ∀ h ∈ Finset.univ.erase i,
      ((P0 ν).pi c).expect
          (fun ω => (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) * m7ab (Y0 (ω h) j)) =
        (P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
          (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := by
    intro j h hh
    have hne : h ≠ i := Finset.ne_of_mem_erase hh
    have h2 : ((P0 ν).pi c).expect (fun ω => m7ab (Y0 (ω h) j)) =
        (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) :=
      FinProb.expect_coord (P0 ν) c h (fun ω0 => m7ab (Y0 ω0 j))
    rw [← h2]
    exact FinProb.expect_pi_indep (P0 ν) c i
      (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) (fun ω => m7ab (Y0 (ω h) j))
      (fun ω a => by
        show m7ab (Y0 (Function.update ω i a h) j) = m7ab (Y0 (ω h) j)
        rw [Function.update_of_ne hne])
  have hj : ∀ j : Fin m, ((P0 ν).pi c).expect
      (fun ω => (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
        ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j)) =
      ∑ h ∈ Finset.univ.erase i,
        (P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
          (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := by
    intro j
    have e : (fun ω : Fin c → Ω0 ν => (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
        ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j)) =
        fun ω => ∑ h ∈ Finset.univ.erase i,
          (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) * m7ab (Y0 (ω h) j) := by
      funext ω
      rw [Finset.mul_sum]
    rw [e, expect_finsum ((P0 ν).pi c) _
      (fun h ω => (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) * m7ab (Y0 (ω h) j))]
    exact Finset.sum_congr rfl fun h hh => hind j h hh
  have hB : ((P0 ν).pi c).expect (fun ω => m7B2 ν D ρ0 i ω) =
      ∑ j ∈ Finset.univ \ D, ((Finset.univ.erase i).card : ℝ) *
        ((P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
          (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j))) := by
    have e : (fun ω : Fin c → Ω0 ν => m7B2 ν D ρ0 i ω) =
        fun ω => ∑ j ∈ Finset.univ \ D, (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
          ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j) := rfl
    rw [e, expect_finsum ((P0 ν).pi c) _
      (fun j ω => (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
        ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hj j, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.erase i).card : ℝ) ≤ c := by
    have h1 : (Finset.univ.erase i).card ≤ c :=
      Finset.card_erase_le.trans (by simp)
    exact_mod_cast h1
  have hEa : ∀ j : Fin m, 0 ≤ (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := fun j =>
    FinProb.m7_expect_nonneg _ _ (fun ω0 => m7ab_nonneg _)
  have hEb : ∀ j : Fin m,
      0 ≤ (P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) := fun j =>
    FinProb.m7_expect_nonneg _ _ (fun ω0 => by split_ifs <;> norm_num)
  have hbound : ∀ j ∈ Finset.univ \ D, ((Finset.univ.erase i).card : ℝ) *
      ((P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
        (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j))) ≤
      δ * (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := by
    intro j hj
    have hjD : j ∉ D := (Finset.mem_sdiff.mp hj).2
    have hb := m7_expect_bj_le ν D hρ0 j
    have h1 : ((Finset.univ.erase i).card : ℝ) *
        (P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) ≤
        (c : ℝ) * (pj ν j * (1 / ρ0)) :=
      mul_le_mul hcard hb (hEb j) (Nat.cast_nonneg _)
    have h2 : (c : ℝ) * (pj ν j * (1 / ρ0)) ≤ δ := by
      have h3 := hdel j hjD
      have e : (c : ℝ) * (pj ν j * (1 / ρ0)) = (c * pj ν j) / ρ0 := by ring
      rw [e, div_le_iff₀ hρ0]
      exact h3
    calc ((Finset.univ.erase i).card : ℝ) *
          ((P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
            (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)))
        = (((Finset.univ.erase i).card : ℝ) *
          (P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1)) *
            (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := by ring
      _ ≤ δ * (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (hEa j)
  have hsumA : ∑ j : Fin m, (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) ≤ (k : ℝ) * u := by
    rw [← expect_finsum (P0 ν) Finset.univ (fun j ω0 => m7ab (Y0 ω0 j))]
    have hpt : ∀ ω0 : Ω0 ν, ∑ j : Fin m, m7ab (Y0 ω0 j) ≤ (k : ℝ) * u := by
      intro ω0
      have e : ∑ j : Fin m, m7ab (Y0 ω0 j) = ((l1 (Y0 ω0) : ℕ) : ℝ) := by
        unfold m7ab l1
        rw [Nat.cast_sum]
      rw [e]
      exact l1_Y0_le ω0
    calc (P0 ν).expect (fun ω0 => ∑ j : Fin m, m7ab (Y0 ω0 j))
        ≤ (P0 ν).expect (fun _ => (k : ℝ) * u) := FinProb.expect_mono _ _ _ hpt
      _ = (k : ℝ) * u := FinProb.expect_const _ _
  rw [hB]
  calc ∑ j ∈ Finset.univ \ D, ((Finset.univ.erase i).card : ℝ) *
        ((P0 ν).expect (fun ω0 => if m7Q ν D j ω0 < ρ0 then (0 : ℝ) else 1) *
          (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)))
      ≤ ∑ j ∈ Finset.univ \ D, δ * (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) :=
        Finset.sum_le_sum hbound
    _ ≤ ∑ j : Fin m, δ * (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun j _ _ => mul_nonneg hδ (hEa j))
    _ = δ * ∑ j : Fin m, (P0 ν).expect (fun ω0 => m7ab (Y0 ω0 j)) := by rw [Finset.mul_sum]
    _ ≤ δ * ((k : ℝ) * u) := mul_le_mul_of_nonneg_left hsumA hδ

/-! ## Pointwise error decomposition for `msg7` -/

section Pointwise

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

lemma m7_natAbs_sg_mul (b : Bool) (x : ℤ) : (sg b * x).natAbs = x.natAbs := by
  unfold sg
  split_ifs <;> simp

lemma m7_natAbs_sub_sgZ_le (ω : Fin c → Ω0 ν) (i : Fin c) (j : Fin m) :
    (Y0 (ω i) j - sg (gb (yseq ω) i.1) * Zfin ω j).natAbs ≤
      ∑ h ∈ Finset.univ.erase i, (Y0 (ω h) j).natAbs := by
  have hZ : Zfin ω j = ∑ h : Fin c, sg (gb (yseq ω) h.1) * Y0 (ω h) j := by
    rw [Zfin_eq, Finset.sum_apply]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp
  have hsplit : sg (gb (yseq ω) i.1) * Y0 (ω i) j +
      ∑ h ∈ Finset.univ.erase i, sg (gb (yseq ω) h.1) * Y0 (ω h) j =
      ∑ h : Fin c, sg (gb (yseq ω) h.1) * Y0 (ω h) j :=
    Finset.add_sum_erase Finset.univ
      (fun h : Fin c => sg (gb (yseq ω) h.1) * Y0 (ω h) j) (Finset.mem_univ i)
  have hss := sg_mul_self (gb (yseq ω) i.1)
  have key : Y0 (ω i) j - sg (gb (yseq ω) i.1) * Zfin ω j =
      -(sg (gb (yseq ω) i.1) *
        ∑ h ∈ Finset.univ.erase i, sg (gb (yseq ω) h.1) * Y0 (ω h) j) := by
    linear_combination (-(sg (gb (yseq ω) i.1))) * hZ + (sg (gb (yseq ω) i.1)) * hsplit +
      (-(Y0 (ω i) j)) * hss
  rw [key, Int.natAbs_neg, m7_natAbs_sg_mul]
  exact (Int.natAbs_sum_le _ _).trans
    (Finset.sum_le_sum fun h _ => (m7_natAbs_sg_mul _ _).le)

lemma m7_msg7_supp (ω : Fin c → Ω0 ν) (i : Fin c) (j : Fin m)
    (hj : j ∉ Pivot.pivots (Usp bad Iof Uf D ω i) D) : msg7 bad Iof Uf D ρ0 ω i j = 0 := by
  unfold msg7
  split_ifs with hb
  · rfl
  · have hn : ¬ Pivot.IsPivot (Usp bad Iof Uf D ω i) D j :=
      fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [corr, hn]

/-- **Pointwise bound.** `‖msg7_i‖₁ ≤ A₁(ω_i) + B₂(ω, i)`. -/
lemma m7_l1_msg7_le (ω : Fin c → Ω0 ν) (i : Fin c) :
    ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ) ≤ m7A1 ν D ρ0 (ω i) + m7B2 ν D ρ0 i ω := by
  have hz : ∀ j, j ∈ D → msg7 bad Iof Uf D ρ0 ω i j = 0 := by
    intro j hj
    apply m7_msg7_supp
    intro hp
    exact (Finset.mem_filter.mp hp).2.1 hj
  have hl1 : ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ) =
      ∑ j : Fin m, (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ) := by
    unfold l1
    rw [Nat.cast_sum]
  have hsub : ∑ j : Fin m, (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ) =
      ∑ j ∈ Finset.univ \ D, (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro j _ hj
    have hjD : j ∈ D := by
      by_contra hjD
      exact hj (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjD⟩)
    rw [hz j hjD]
    simp
  have hterm : ∀ j ∈ Finset.univ \ D,
      (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ) ≤
        m7ab (Y0 (ω i) j) * (if m7Q ν D j (ω i) < ρ0 then (1 : ℝ) else 0) +
        (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
          ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j) := by
    intro j _
    have hval : (msg7 bad Iof Uf D ρ0 ω i j).natAbs ≤
        (if m7Q ν D j (ω i) < ρ0 then (Y0 (ω i) j).natAbs
          else ∑ h ∈ Finset.univ.erase i, (Y0 (ω h) j).natAbs) := by
      by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
      · have h0 : msg7 bad Iof Uf D ρ0 ω i = 0 := by
          unfold msg7
          rw [if_pos hb]
        rw [h0]
        simp
      · have e7 : msg7 bad Iof Uf D ρ0 ω i =
            corr (T0 (ω i)) (Usp bad Iof Uf D ω i) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω)
              (Y0 (ω i)) := by
          unfold msg7
          rw [if_neg hb]
        rw [e7]
        by_cases hp : Pivot.IsPivot (Usp bad Iof Uf D ω i) D j
        · have ec : corr (T0 (ω i)) (Usp bad Iof Uf D ω i) D ρ0 (sg (gb (yseq ω) i.1))
              (Zfin ω) (Y0 (ω i)) j =
              Y0 (ω i) j - guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) j
                (Y0 (ω i)) := by
            simp only [corr, hp, ↓reduceIte]
          rw [ec]
          unfold guessF
          by_cases hq : qcond (typeVals (T0 (ω i))) (Finset.univ \ D) j (Y0 (ω i)) < ρ0
          · have hq' : m7Q ν D j (ω i) < ρ0 := hq
            rw [if_pos hq, if_pos hq']
            simp
          · have hq' : ¬ m7Q ν D j (ω i) < ρ0 := hq
            rw [if_neg hq, if_neg hq']
            exact m7_natAbs_sub_sgZ_le ω i j
        · have ec : corr (T0 (ω i)) (Usp bad Iof Uf D ω i) D ρ0 (sg (gb (yseq ω) i.1))
              (Zfin ω) (Y0 (ω i)) j = 0 := by
            simp only [corr, hp, ↓reduceIte]
          rw [ec]
          simp
    have hcast : (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ) ≤
        (if m7Q ν D j (ω i) < ρ0 then m7ab (Y0 (ω i) j)
          else ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j)) := by
      by_cases hq : m7Q ν D j (ω i) < ρ0
      · rw [if_pos hq] at hval ⊢
        simp only [m7ab]
        exact_mod_cast hval
      · rw [if_neg hq] at hval ⊢
        have h5 := (Nat.cast_le (α := ℝ)).mpr hval
        rw [Nat.cast_sum] at h5
        exact h5
    have hnn : 0 ≤ ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j) :=
      Finset.sum_nonneg fun h _ => m7ab_nonneg _
    by_cases hq : m7Q ν D j (ω i) < ρ0
    · simp only [if_pos hq] at hcast ⊢
      linarith
    · simp only [if_neg hq] at hcast ⊢
      linarith
  rw [hl1, hsub]
  calc ∑ j ∈ Finset.univ \ D, (((msg7 bad Iof Uf D ρ0 ω i j).natAbs : ℕ) : ℝ)
      ≤ ∑ j ∈ Finset.univ \ D, (m7ab (Y0 (ω i) j) *
          (if m7Q ν D j (ω i) < ρ0 then (1 : ℝ) else 0) +
          (if m7Q ν D j (ω i) < ρ0 then (0 : ℝ) else 1) *
            ∑ h ∈ Finset.univ.erase i, m7ab (Y0 (ω h) j)) := Finset.sum_le_sum hterm
    _ = m7A1 ν D ρ0 (ω i) + m7B2 ν D ρ0 i ω := by
        rw [Finset.sum_add_distrib]
        rfl

/-- **`𝔼 ∑_i ‖msg7_i‖₁ ≤ c (s + δ) w`.** -/
theorem m7_expect_l1_le (hρ0 : 0 < ρ0) (hρ1 : ρ0 < 1) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (hdel : ∀ j, j ∉ D → (c : ℝ) * pj ν j ≤ δ * ρ0)
    (hLw : ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (1 / ρ0) * ((k : ℝ) * u) * s ^ 2) :
    ((P0 ν).pi c).expect
        (fun ω => ∑ i : Fin c, ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ)) ≤
      c * (s * ((k : ℝ) * u) + δ * ((k : ℝ) * u)) := by
  rw [expect_finsum ((P0 ν).pi c) _
    (fun i ω => ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ))]
  have hi : ∀ i : Fin c, ((P0 ν).pi c).expect
      (fun ω => ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ)) ≤
      s * ((k : ℝ) * u) + δ * ((k : ℝ) * u) := by
    intro i
    have h1 : ((P0 ν).pi c).expect (fun ω => ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ)) ≤
        ((P0 ν).pi c).expect (fun ω => m7A1 ν D ρ0 (ω i) + m7B2 ν D ρ0 i ω) :=
      FinProb.expect_mono _ _ _ (fun ω => m7_l1_msg7_le bad Iof Uf D ρ0 ω i)
    rw [FinProb.m7_expect_add] at h1
    have h2 : ((P0 ν).pi c).expect (fun ω => m7A1 ν D ρ0 (ω i)) =
        (P0 ν).expect (m7A1 ν D ρ0) := FinProb.expect_coord (P0 ν) c i (m7A1 ν D ρ0)
    rw [h2] at h1
    have h3 := m7_expect_A1_le ν D hρ0 hρ1 hs hLw
    have h4 := m7_expect_B2_le ν D hρ0 hδ hdel i
    linarith
  calc ∑ i : Fin c, ((P0 ν).pi c).expect (fun ω => ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ))
      ≤ ∑ _i : Fin c, (s * ((k : ℝ) * u) + δ * ((k : ℝ) * u)) :=
        Finset.sum_le_sum fun i _ => hi i
    _ = c * (s * ((k : ℝ) * u) + δ * ((k : ℝ) * u)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The cost of `M7` -/

/-- The compressed correction array: `n` slots for each index, flattened to `Fin (c * n)`. -/
def m7X (n : ℕ) (ω : Fin c → Ω0 ν) : Fin (c * n) → ℤ := fun t =>
  m7cmp (Pivot.pivots (Usp bad Iof Uf D ω (finProdFinEquiv.symm t).1) D) n
    (msg7 bad Iof Uf D ρ0 ω (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2

/-- `‖X‖₁ ≤ ∑_i ‖msg7_i‖₁` when each good index has at most `n` pivots. -/
lemma m7_l1_X_le {n : ℕ}
    (hpiv : ∀ (ω : Fin c → Ω0 ν) (i : Fin c), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (Pivot.pivots (Usp bad Iof Uf D ω i) D).card ≤ n) (ω : Fin c → Ω0 ν) :
    ((l1 (m7X bad Iof Uf D ρ0 n ω) : ℕ) : ℝ) ≤
      ∑ i : Fin c, ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ) := by
  have h1 : l1 (m7X bad Iof Uf D ρ0 n ω) = ∑ i : Fin c,
      l1 (m7cmp (Pivot.pivots (Usp bad Iof Uf D ω i) D) n (msg7 bad Iof Uf D ρ0 ω i)) := by
    have h := Equiv.sum_comp (finProdFinEquiv.symm : Fin (c * n) ≃ Fin c × Fin n)
      (fun p : Fin c × Fin n => (m7cmp (Pivot.pivots (Usp bad Iof Uf D ω p.1) D) n
        (msg7 bad Iof Uf D ρ0 ω p.1) p.2).natAbs)
    rw [Fintype.sum_prod_type] at h
    exact h
  rw [h1]
  push_cast
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
  · have h0 : msg7 bad Iof Uf D ρ0 ω i = 0 := by
      unfold msg7
      rw [if_pos hb]
    rw [h0, m7cmp_zero]
    simp [l1]
  · exact_mod_cast m7cmp_l1_le (hpiv ω i hb) _

/-- The compressed array and the prefix determine `msg7`. -/
lemma m7_msg7_eq {n : ℕ}
    (hpiv : ∀ (ω : Fin c → Ω0 ν) (i : Fin c), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (Pivot.pivots (Usp bad Iof Uf D ω i) D).card ≤ n)
    {ω ω' : Fin c → Ω0 ν}
    (hX : m7X bad Iof Uf D ρ0 n ω' = m7X bad Iof Uf D ρ0 n ω)
    (hpre : pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6 ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6 ω) :
    msg7 bad Iof Uf D ρ0 ω' = msg7 bad Iof Uf D ρ0 ω := by
  obtain ⟨ht, hm⟩ := pre_unpack bad Iof Uf D ρ0 hpre
  have h5 : msg5 bad Iof D ω' = msg5 bad Iof D ω :=
    mseq_5 bad Iof Uf D ρ0 (j := 6) (by norm_num) hm
  have hK : Kset ν D ω' = Kset ν D ω :=
    kset_of_prefix bad Iof Uf D ρ0 (j := 6) (by norm_num) hm
  have hfl : msgFlags bad D ω' = msgFlags bad D ω :=
    mseq_flags bad Iof Uf D ρ0 (j := 6) (by norm_num) hm
  funext i
  have hbad : bad (T0 (ω' i)) (Jset ν D i ω') ↔ bad (T0 (ω i)) (Jset ν D i ω) := by
    rw [← flag_true_iff bad D ω' i, ← flag_true_iff bad D ω i, congrFun hfl i]
  by_cases hb : bad (T0 (ω i)) (Jset ν D i ω)
  · have hb' : bad (T0 (ω' i)) (Jset ν D i ω') := hbad.mpr hb
    have h0 : msg7 bad Iof Uf D ρ0 ω i = 0 := by
      unfold msg7
      rw [if_pos hb]
    have h0' : msg7 bad Iof Uf D ρ0 ω' i = 0 := by
      unfold msg7
      rw [if_pos hb']
    rw [h0, h0']
  · have hb' : ¬ bad (T0 (ω' i)) (Jset ν D i ω') := fun h => hb (hbad.mp h)
    have ht_i : T0 (ω' i) = T0 (ω i) := congrFun ht i
    have h5i : msg5 bad Iof D ω' i = msg5 bad Iof D ω i := congrFun h5 i
    have hU : Usp bad Iof Uf D ω' i = Usp bad Iof Uf D ω i := by
      unfold Usp
      rw [ht_i, h5i, hK]
    have hcmp : m7cmp (Pivot.pivots (Usp bad Iof Uf D ω i) D) n
        (msg7 bad Iof Uf D ρ0 ω' i) =
        m7cmp (Pivot.pivots (Usp bad Iof Uf D ω i) D) n (msg7 bad Iof Uf D ρ0 ω i) := by
      funext r
      have h2 := congrFun hX (finProdFinEquiv (i, r))
      simp only [m7X, Equiv.symm_apply_apply] at h2
      rw [hU] at h2
      exact h2
    exact m7cmp_inj (hpiv ω i hb)
      (fun j hj => m7_msg7_supp bad Iof Uf D ρ0 ω i j hj)
      (fun j hj => by
        have hj' : j ∉ Pivot.pivots (Usp bad Iof Uf D ω' i) D := by rw [hU]; exact hj
        exact m7_msg7_supp bad Iof Uf D ρ0 ω' i j hj')
      hcmp

/-- **Cost of `M7` (entropy form).** If every good index has at most `n` pivots, then for `λ > 0`,
`H(M7 | T, M1..M6) ≤ λ 𝔼 ∑_i ‖msg7_i‖₁ + c n log((1+e^{-λ})/(1-e^{-λ}))`. -/
theorem cost7 {n : ℕ}
    (hpiv : ∀ (ω : Fin c → Ω0 ν) (i : Fin c), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (Pivot.pivots (Usp bad Iof Uf D ω i) D).card ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 6)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6) ≤
      lam * ((P0 ν).pi c).expect
          (fun ω => ∑ i : Fin c, ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ)) +
        (c : ℝ) * n * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) := by
  have h1 : ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 6)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6) ≤
      ((P0 ν).pi c).condEnt (m7X bad Iof Uf D ρ0 n)
        (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6) := by
    refine ((P0 ν).pi c).condEnt_le_of_determined (fun ω ω' hX hpre => ?_)
    have h := m7_msg7_eq bad Iof Uf D ρ0 hpiv hX hpre
    simp only [Mseq]
    rw [h]
  have h2 := ((P0 ν).pi c).condEnt_le_ent (m7X bad Iof Uf D ρ0 n)
    (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6)
  have h3 := ((P0 ν).pi c).ent_int_array_le (m7X bad Iof Uf D ρ0 n) lam hlam
  have h4 : ((P0 ν).pi c).expect (fun ω => ((l1 (m7X bad Iof Uf D ρ0 n ω) : ℕ) : ℝ)) ≤
      ((P0 ν).pi c).expect
        (fun ω => ∑ i : Fin c, ((l1 (msg7 bad Iof Uf D ρ0 ω i) : ℕ) : ℝ)) :=
    FinProb.expect_mono _ _ _ (fun ω => m7_l1_X_le bad Iof Uf D ρ0 hpiv ω)
  have h5 := mul_le_mul_of_nonneg_left h4 hlam.le
  have e : (((c * n : ℕ)) : ℝ) = (c : ℝ) * n := Nat.cast_mul _ _
  rw [e] at h3
  linarith

/-- **Cost of `M7`, with the correction bound.** If, in addition, `c p_j ≤ δ ρ0` for `j ∉ D` and
`∑_τ ν(τ) log |τ| ≤ log(1/ρ0) · w · s²`, then
`H(M7 | T, M1..M6) ≤ λ c (s + δ) w + c n log((1+e^{-λ})/(1-e^{-λ}))`. -/
theorem cost7_bound {n : ℕ}
    (hpiv : ∀ (ω : Fin c → Ω0 ν) (i : Fin c), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (Pivot.pivots (Usp bad Iof Uf D ω i) D).card ≤ n)
    {lam : ℝ} (hlam : 0 < lam) (hρ0 : 0 < ρ0) (hρ1 : ρ0 < 1) {s δ : ℝ} (hs : 0 < s)
    (hδ : 0 ≤ δ) (hdel : ∀ j, j ∉ D → (c : ℝ) * pj ν j ≤ δ * ρ0)
    (hLw : ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (1 / ρ0) * ((k : ℝ) * u) * s ^ 2) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 6)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 6) ≤
      lam * (c * (s * ((k : ℝ) * u) + δ * ((k : ℝ) * u))) +
        (c : ℝ) * n * Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam))) := by
  have h1 := cost7 bad Iof Uf D ρ0 hpiv hlam
  have h2 := m7_expect_l1_le bad Iof Uf D ρ0 hρ0 hρ1 hs hδ hdel hLw
  have h3 := mul_le_mul_of_nonneg_left h2 hlam.le
  linarith

end Pointwise

end Experiment
end LocalCount.Level
