import LocalCount.Defs
import LocalCount.L1.Gibbs
import LocalCount.L1.Prediction

/-!
# Counting form of the chain rule (Corollary 1.6, direction ⇒)

`phi F j` is the average over `j`-masks `M` and `X ∈ F` of `log |cls F M X|`.  Revealing one more
cell lowers it by at least `log 2` times the Bayes error, so
`log 2 · ∑_{j<B} e_j ≤ log |F|`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma sum_le_by_class {α β : Type*} [DecidableEq β] (F : Finset α) (c : α → β) (u v : α → ℝ)
    (h : ∀ x ∈ F, ∑ y ∈ F.filter (fun y => c y = c x), v y ≤
      ∑ y ∈ F.filter (fun y => c y = c x), u y) :
    ∑ x ∈ F, v x ≤ ∑ x ∈ F, u x := by
  have hmaps : ∀ x ∈ F, c x ∈ F.image c := fun x hx => Finset.mem_image_of_mem c hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps u, ← Finset.sum_fiberwise_of_maps_to hmaps v]
  apply Finset.sum_le_sum
  intro b hb
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.mp hb
  exact h x0 hx0

lemma fiber_eq {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (x : SignMatrix n) :
    F.filter (fun y => cls F M y = cls F M x) = cls F M x := by
  ext y
  constructor
  · intro hy
    obtain ⟨hyF, heq⟩ := Finset.mem_filter.mp hy
    have : y ∈ cls F M y := Finset.mem_filter.mpr ⟨hyF, fun p _ => rfl⟩
    rw [heq] at this
    exact this
  · intro hy
    obtain ⟨hyF, hag⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hyF, cls_eq F M hag⟩

lemma cls_insert {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (c : Cell n)
    (X : SignMatrix n) :
    cls F (insert c M) X = (cls F M X).filter (fun Y => Y c.1 c.2 = X c.1 c.2) := by
  ext Y
  simp only [cls, Finset.mem_filter]
  constructor
  · rintro ⟨hY, hag⟩
    exact ⟨⟨hY, fun p hp => hag p (Finset.mem_insert_of_mem hp)⟩,
      (hag c (Finset.mem_insert_self _ _)).symm⟩
  · rintro ⟨⟨hY, hag⟩, hc⟩
    refine ⟨hY, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hc.symm
    · exact hag p hp'

lemma mix_ge_aux {P Q : ℕ} (h : P ≤ Q) :
    Real.log 2 * (P : ℝ) ≤ (P : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log P) +
      (Q : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log Q) := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · simp
  have hQ : 0 < Q := lt_of_lt_of_le hP h
  have hPr : (0 : ℝ) < P := by exact_mod_cast hP
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hk : (Q : ℝ) ≤ ((P + Q : ℕ) : ℝ) := by push_cast; linarith
  have hk2 : 2 * (P : ℝ) ≤ ((P + Q : ℕ) : ℝ) := by
    push_cast
    have : (P : ℝ) ≤ Q := by exact_mod_cast h
    linarith
  have h1 : Real.log Q ≤ Real.log ((P + Q : ℕ) : ℝ) := Real.log_le_log hQr hk
  have h2 : Real.log 2 + Real.log P ≤ Real.log ((P + Q : ℕ) : ℝ) := by
    rw [← Real.log_mul (by norm_num) hPr.ne']
    exact Real.log_le_log (by positivity) hk2
  have h3 : 0 ≤ (Q : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log Q) :=
    mul_nonneg hQr.le (by linarith)
  have h4 : Real.log 2 * (P : ℝ) ≤ (P : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log P) := by
    nlinarith
  linarith

lemma mix_ge (P Q : ℕ) :
    Real.log 2 * ((min P Q : ℕ) : ℝ) ≤ (P : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log P) +
      (Q : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log Q) := by
  rcases le_total P Q with h | h
  · rw [min_eq_left h]
    exact mix_ge_aux h
  · rw [min_eq_right h]
    have := mix_ge_aux h
    rw [Nat.add_comm] at this
    linarith

/-- Total `log` class size. -/
def Slog {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) : ℝ :=
  ∑ X ∈ F, Real.log ((cls F M X).card : ℝ)

lemma class_gain {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (c : Cell n) :
    Real.log 2 * errMass F M c ≤ Slog F M - Slog F (insert c M) := by
  unfold Slog errMass
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine sum_le_by_class F (fun X => cls F M X) _ _ ?_
  intro x hx
  try beta_reduce
  rw [fiber_eq]
  have hK : ∀ y ∈ cls F M x, cls F M y = cls F M x := fun y hy =>
    cls_eq F M (Finset.mem_filter.mp hy).2
  have hKpos : 0 < (cls F M x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, fun p _ => rfl⟩⟩
  have hKpos' : ((cls F M x).card : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ((cls F M x).filter fun Y => Y c.1 c.2 = true).card := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ((cls F M x).filter fun Y => Y c.1 c.2 = false).card := ⟨_, rfl⟩
  have hQ' : ((cls F M x).filter fun y => ¬ y c.1 c.2 = true).card = Q := by
    rw [hQ]
    congr 1
    try (apply Finset.filter_congr; intro y _; simp)
  have hkPQ : (cls F M x).card = P + Q := by
    have := Finset.card_filter_add_card_filter_not (s := cls F M x)
      (fun y => y c.1 c.2 = true)
    rw [hQ'] at this
    rw [← hP] at this
    omega
  -- right side
  have hR : ∑ y ∈ cls F M x, Real.log 2 *
      ((min ((((cls F M y).filter fun Y => Y c.1 c.2 = true).card : ℕ) : ℝ)
        ((((cls F M y).filter fun Y => Y c.1 c.2 = false).card : ℕ) : ℝ)) /
        ((cls F M y).card : ℝ)) = Real.log 2 * ((min P Q : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ => Real.log 2 *
      ((min ((((cls F M x).filter fun Y => Y c.1 c.2 = true).card : ℕ) : ℝ)
        ((((cls F M x).filter fun Y => Y c.1 c.2 = false).card : ℕ) : ℝ)) /
        ((cls F M x).card : ℝ)))
      (fun y hy => by first | (rw [hK y hy]; done) | (rw [hK y hy]; simp [Nat.cast_min]))]
    rw [Finset.sum_const, nsmul_eq_mul, ← hP, ← hQ]
    push_cast
    field_simp
  -- left side
  have hL : ∑ y ∈ cls F M x, (Real.log ((cls F M y).card : ℝ) -
      Real.log ((cls F (insert c M) y).card : ℝ)) =
      (P : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log P) +
      (Q : ℝ) * (Real.log ((P + Q : ℕ) : ℝ) - Real.log Q) := by
    have hterm : ∀ y ∈ cls F M x, (Real.log ((cls F M y).card : ℝ) -
        Real.log ((cls F (insert c M) y).card : ℝ)) =
        if y c.1 c.2 = true then (Real.log ((P + Q : ℕ) : ℝ) - Real.log P)
        else (Real.log ((P + Q : ℕ) : ℝ) - Real.log Q) := by
      intro y hy
      rw [hK y hy, cls_insert, hK y hy, ← hkPQ]
      by_cases hyc : y c.1 c.2 = true
      · rw [if_pos hyc]
        have : ((cls F M x).filter fun Y => Y c.1 c.2 = y c.1 c.2).card = P := by
          rw [hP, hyc]
        rw [this]
      · rw [if_neg hyc]
        have hyf : y c.1 c.2 = false := by simpa using hyc
        have : ((cls F M x).filter fun Y => Y c.1 c.2 = y c.1 c.2).card = Q := by
          rw [hQ, hyf]
        rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
      nsmul_eq_mul, ← hP, hQ']
  rw [hR, hL]
  exact mix_ge P Q

/-- Double counting: each `(j+1)`-set arises from `j+1` pairs `(M, c)`. -/
lemma sum_succ_swap {n : ℕ} (G : Finset (Cell n) → ℝ) (j : ℕ) :
    ∑ M ∈ powersetCard j (univ : Finset (Cell n)), ∑ c ∈ univ \ M, G (insert c M) =
      ((j : ℝ) + 1) * ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), G M' := by
  have h2 : ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), ((j : ℝ) + 1) * G M' =
      ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), ∑ c ∈ M', G M' := by
    apply Finset.sum_congr rfl
    intro M' hM'
    rw [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hM').2]
    push_cast
    rfl
  rw [Finset.mul_sum, h2, Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (⟨insert p.2 p.1, p.2⟩ : Σ _ : Finset (Cell n), Cell n))
    (fun p _ => (⟨p.1.erase p.2, p.2⟩ : Σ _ : Finset (Cell n), Cell n)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨M, c⟩ h
    obtain ⟨hM, hc⟩ := Finset.mem_sigma.mp h
    have hcM : c ∉ M := (Finset.mem_sdiff.mp hc).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_insert_self _ _⟩
    rw [Finset.card_insert_of_notMem hcM, (Finset.mem_powersetCard.mp hM).2]
  · rintro ⟨M', c⟩ h
    obtain ⟨hM, hc⟩ := Finset.mem_sigma.mp h
    refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩⟩
    rw [Finset.card_erase_of_mem hc, (Finset.mem_powersetCard.mp hM).2]
    rfl
  · rintro ⟨M, c⟩ h
    obtain ⟨hM, hc⟩ := Finset.mem_sigma.mp h
    have hcM : c ∉ M := (Finset.mem_sdiff.mp hc).2
    show (⟨(insert c M).erase c, c⟩ : Σ _ : Finset (Cell n), Cell n) = ⟨M, c⟩
    rw [Finset.erase_insert hcM]
  · rintro ⟨M', c⟩ h
    obtain ⟨hM, hc⟩ := Finset.mem_sigma.mp h
    show (⟨insert c (M'.erase c), c⟩ : Σ _ : Finset (Cell n), Cell n) = ⟨M', c⟩
    rw [Finset.insert_erase hc]
  · rintro ⟨M, c⟩ h
    rfl

lemma Slog_nonneg {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) : 0 ≤ Slog F M := by
  apply Finset.sum_nonneg
  intro X hX
  apply Real.log_nonneg
  have : 0 < (cls F M X).card :=
    Finset.card_pos.mpr ⟨X, Finset.mem_filter.mpr ⟨hX, fun p _ => rfl⟩⟩
  exact_mod_cast this

/-- Average of `Slog` over the `j`-masks. -/
def phi {n : ℕ} (F : Finset (SignMatrix n)) (j : ℕ) : ℝ :=
  (∑ M ∈ powersetCard j (univ : Finset (Cell n)), Slog F M) /
    ((F.card : ℝ) * (Nat.choose (n ^ 2) j : ℝ))

lemma phi_nonneg {n : ℕ} (F : Finset (SignMatrix n)) (j : ℕ) : 0 ≤ phi F j := by
  unfold phi
  exact div_nonneg (Finset.sum_nonneg (fun M _ => Slog_nonneg F M)) (by positivity)

lemma phi_zero {n : ℕ} (F : Finset (SignMatrix n)) (hne : F.Nonempty) :
    phi F 0 = Real.log (F.card : ℝ) := by
  unfold phi
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  rw [Finset.powersetCard_zero, Finset.sum_singleton, Nat.choose_zero_right]
  have : Slog F ∅ = (F.card : ℝ) * Real.log (F.card : ℝ) := by
    unfold Slog
    have hc : ∀ X ∈ F, cls F ∅ X = F := by
      intro X _
      unfold cls
      apply Finset.filter_true_of_mem
      intro Y _ p hp
      exact absurd hp (Finset.notMem_empty _)
    rw [Finset.sum_congr rfl (fun X hX => by rw [hc X hX]), Finset.sum_const, nsmul_eq_mul]
  rw [this]
  push_cast
  field_simp

lemma phi_step {n : ℕ} (F : Finset (SignMatrix n)) (hne : F.Nonempty) {j : ℕ} (hj : j < n ^ 2) :
    Real.log 2 * predErr F j ≤ phi F j - phi F (j + 1) := by
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hcells : (univ : Finset (Cell n)).card = n ^ 2 := by simp [sq]
  have hBpos : (0 : ℝ) < (Nat.choose (n ^ 2) j : ℝ) := by exact_mod_cast Nat.choose_pos hj.le
  have hB1pos : (0 : ℝ) < (Nat.choose (n ^ 2) (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos hj
  have hnj : (0 : ℝ) < (n : ℝ) ^ 2 - j := by
    have : (j : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hj
    linarith
  have hchoose : (Nat.choose (n ^ 2) (j + 1) : ℝ) * ((j : ℝ) + 1) =
      (Nat.choose (n ^ 2) j : ℝ) * ((n : ℝ) ^ 2 - j) := by
    have h := Nat.choose_succ_right_eq (n ^ 2) j
    have h' : ((Nat.choose (n ^ 2) (j + 1) * (j + 1) : ℕ) : ℝ) =
        ((Nat.choose (n ^ 2) j * (n ^ 2 - j) : ℕ) : ℝ) := by rw [h]
    push_cast [Nat.cast_sub hj.le] at h'
    exact h'
  -- gain over all pairs
  have hcard : ∀ M ∈ powersetCard j (univ : Finset (Cell n)), ((univ \ M).card : ℝ) =
      (n : ℝ) ^ 2 - j := by
    intro M hM
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ M)
    rw [hcells, (Finset.mem_powersetCard.mp hM).2] at h1
    have h2 : ((univ \ M).card : ℝ) + j = (n : ℝ) ^ 2 := by exact_mod_cast h1
    linarith
  have hsw : ∑ M ∈ powersetCard j (univ : Finset (Cell n)), ∑ c ∈ univ \ M, Slog F (insert c M) =
      ((j : ℝ) + 1) * ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), Slog F M' :=
    sum_succ_swap (Slog F) j
  have hgain : Real.log 2 * ∑ M ∈ powersetCard j (univ : Finset (Cell n)),
      ∑ c ∈ univ \ M, errMass F M c ≤
      ((n : ℝ) ^ 2 - j) * ∑ M ∈ powersetCard j (univ : Finset (Cell n)), Slog F M -
        ((j : ℝ) + 1) * ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), Slog F M' := by
    calc Real.log 2 * ∑ M ∈ powersetCard j (univ : Finset (Cell n)),
          ∑ c ∈ univ \ M, errMass F M c
        = ∑ M ∈ powersetCard j (univ : Finset (Cell n)),
            ∑ c ∈ univ \ M, Real.log 2 * errMass F M c := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun M _ => Finset.mul_sum _ _ _)
      _ ≤ ∑ M ∈ powersetCard j (univ : Finset (Cell n)),
            ∑ c ∈ univ \ M, (Slog F M - Slog F (insert c M)) :=
          Finset.sum_le_sum (fun M _ => Finset.sum_le_sum (fun c _ => class_gain F M c))
      _ = ∑ M ∈ powersetCard j (univ : Finset (Cell n)),
            (((n : ℝ) ^ 2 - j) * Slog F M - ∑ c ∈ univ \ M, Slog F (insert c M)) :=
          Finset.sum_congr rfl (fun M hM => by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard M hM])
      _ = ((n : ℝ) ^ 2 - j) * ∑ M ∈ powersetCard j (univ : Finset (Cell n)), Slog F M -
            ((j : ℝ) + 1) * ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), Slog F M' := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsw]
  unfold phi predErr
  have hden : (F.card : ℝ) * (Nat.choose (n ^ 2) j : ℝ) * ((n : ℝ) ^ 2 - j) ≠ 0 := by positivity
  set A := ∑ M ∈ powersetCard j (univ : Finset (Cell n)), ∑ c ∈ univ \ M, errMass F M c
  set T0 := ∑ M ∈ powersetCard j (univ : Finset (Cell n)), Slog F M
  set T1 := ∑ M' ∈ powersetCard (j + 1) (univ : Finset (Cell n)), Slog F M'
  have e : T0 / ((F.card : ℝ) * (Nat.choose (n ^ 2) j : ℝ)) -
      T1 / ((F.card : ℝ) * (Nat.choose (n ^ 2) (j + 1) : ℝ)) =
      (((n : ℝ) ^ 2 - j) * T0 - ((j : ℝ) + 1) * T1) /
        ((F.card : ℝ) * (Nat.choose (n ^ 2) j : ℝ) * ((n : ℝ) ^ 2 - j)) := by
    have h1 : (Nat.choose (n ^ 2) (j + 1) : ℝ) = (Nat.choose (n ^ 2) j : ℝ) * ((n : ℝ) ^ 2 - j) /
        ((j : ℝ) + 1) := by
      rw [eq_div_iff (by positivity)]
      exact hchoose
    rw [h1]
    field_simp
  rw [e, mul_div_assoc']
  exact div_le_div_of_nonneg_right hgain (mul_pos (mul_pos hFpos hBpos) hnj).le

lemma chain {n : ℕ} (F : Finset (SignMatrix n)) (hne : F.Nonempty) {B : ℕ} (hB : B ≤ n ^ 2) :
    Real.log 2 * ∑ j ∈ range B, predErr F j ≤ Real.log (F.card : ℝ) - phi F B := by
  induction B with
  | zero => simp [phi_zero F hne]
  | succ B ih =>
    have h := ih (by omega)
    have hs := phi_step F hne (by omega : B < n ^ 2)
    rw [Finset.sum_range_succ, mul_add]
    linarith

theorem exists_small_err {n : ℕ} (F : Finset (SignMatrix n)) (hne : F.Nonempty) {B : ℕ}
    (hB0 : 0 < B) (hB : B ≤ n ^ 2) :
    ∃ j, j < B ∧ predErr F j ≤ Real.log (F.card : ℝ) / (B * Real.log 2) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hne' : (range B).Nonempty := ⟨0, Finset.mem_range.mpr hB0⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (range B) (fun j => predErr F j) hne'
  refine ⟨j, Finset.mem_range.mp hj, ?_⟩
  have h1 := chain F hne hB
  have h2 := phi_nonneg F B
  have h3 : (B : ℝ) * predErr F j ≤ ∑ i ∈ range B, predErr F i := by
    have := Finset.card_nsmul_le_sum (range B) (fun i => predErr F i) (predErr F j) hmin
    simpa using this
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end L1
end LocalCount
