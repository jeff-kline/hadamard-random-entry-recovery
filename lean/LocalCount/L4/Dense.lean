import LocalCount.L4.Rec
import LocalCount.L4.Combine

/-!
# Dense range from the row bound (plan D1 and D3 assembly)

`dense_of_rows : RowsBound B → 1 ≤ B → DenseBound B`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

/-- Row and column distance profile of `Y` relative to `H`. -/
def profile {n : ℕ} (H Y : SignMatrix n) : (Fin n → ℕ) × (Fin n → ℕ) :=
  (fun i => rdist H Y i, fun c => cdist H Y c)

lemma Fa_le_sum (a : ℕ → ℕ) (m n : ℕ) (h : (m + 1) / 2 ≤ n) :
    Fa a m ≤ ∑ i ∈ range n, (a i : ℝ) :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hx) h))
    (fun _ _ _ => Nat.cast_nonneg _)

lemma logc_empty_le {α : Type*} {F : Finset α} (h : F = ∅) : logc F ≤ 0 := by
  have : logc F ≤ Real.log 1 :=
    logc_le_of_card_le (by rw [h]; simp) le_rfl
  rw [Real.log_one] at this
  exact this

theorem dense_of_rows {B : ℝ} (hB : RowsBound B) (hB1 : 1 ≤ B) : DenseBound B := by
  intro n hn H d hnd hd2
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hx : 0 < Real.log n := Real.log_pos (by linarith)
  have hB0 : 0 ≤ B := by linarith
  have hdR : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogn1 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hR1 : 0 ≤ 48 * B * d / Real.log n :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) hdR) hx.le
  have hR2 : 0 ≤ 6 * B * (n : ℝ) ^ ((39 : ℝ) / 20) :=
    mul_nonneg (mul_nonneg (by norm_num) hB0) (Real.rpow_nonneg hnpos.le _)
  have hR3 : 0 ≤ (n : ℝ) * Real.log 2 := mul_nonneg hnpos.le hlog2
  have hR4 : 0 ≤ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) :=
    mul_nonneg (mul_nonneg (by norm_num) hnpos.le) hlogn1
  obtain ⟨F, hFdef⟩ : ∃ F : Finset (SignMatrix n), F = (hadamards n).filter fun Y => hdist H Y ≤ d :=
    ⟨_, rfl⟩
  have hgoal : Real.log (max 1 (localCount H d : ℝ)) = logc F := by
    rw [hFdef]; first | rfl | skip
  rw [hgoal]
  by_cases hFne : F.Nonempty
  swap
  · have h0 := logc_empty_le (Finset.not_nonempty_iff_eq_empty.mp hFne)
    linarith
  -- profile fibre
  obtain ⟨G, hGF, hGne, hGc, hlogF⟩ := fibre_log F hFne (profile H)
  have hsub : F.image (profile H) ⊆
      (Fintype.piFinset fun _ : Fin n => range (n + 1)) ×ˢ
        (Fintype.piFinset fun _ : Fin n => range (n + 1)) := by
    intro p hp
    obtain ⟨Y, _, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
    exact ⟨fun i => Nat.lt_succ_of_le (rdist_le H Y i),
      fun c => Nat.lt_succ_of_le (cdist_le H Y c)⟩
  have hcard : (F.image (profile H)).card ≤ (n + 1) ^ n * (n + 1) ^ n := by
    calc (F.image (profile H)).card ≤ _ := Finset.card_le_card hsub
      _ = (n + 1) ^ n * (n + 1) ^ n := by
          simp [Finset.card_product, Fintype.card_piFinset]
  have hcardR : ((F.image (profile H)).card : ℝ) ≤ ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) ^ n := by
    exact_mod_cast hcard
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ n := one_le_pow_aux (by linarith) n
  have himg : logc (F.image (profile H)) ≤ 2 * (n : ℝ) * Real.log ((n : ℝ) + 1) := by
    have h1 := logc_le_of_card_le hcardR (by first | exact one_le_mul_of_one_le_of_one_le hn1 hn1 | nlinarith)
    have hne : ((n : ℝ) + 1) ^ n ≠ 0 := by positivity
    rw [Real.log_mul hne hne, Real.log_pow] at h1
    linarith
  -- a representative and the sorting permutations
  obtain ⟨Y1, hY1⟩ := hGne
  have hY1F : Y1 ∈ F := hGF hY1
  have hY1d : hdist H Y1 ≤ d := by
    have := hY1F
    rw [hFdef, Finset.mem_filter] at this
    exact this.2
  obtain ⟨σ, hσ⟩ := exists_sort (fun i => rdist H Y1 i)
  obtain ⟨τ, hτ⟩ := exists_sort (fun c => cdist H Y1 c)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, a = extN (fun i => rdist H Y1 (σ i)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ → ℕ, b = extN (fun c => cdist H Y1 (τ c)) := ⟨_, rfl⟩
  have ha_anti : Antitone a := by rw [ha]; exact extN_antitone _ hσ
  have hb_anti : Antitone b := by rw [hb]; exact extN_antitone _ hτ
  have hmemF : ∀ Y ∈ G, IsHadamard Y := by
    intro Y hY
    have := hGF hY
    rw [hFdef, Finset.mem_filter] at this
    exact (Finset.mem_filter.mp this.1).2
  have hprof : ∀ Y ∈ G, profile H Y = profile H Y1 := fun Y hY => hGc Y hY Y1 hY1
  have hrowEq : ∀ Y ∈ G, ∀ i, rdist H Y i = rdist H Y1 i := fun Y hY i =>
    congrFun (congrArg Prod.fst (hprof Y hY)) i
  have hcolEq : ∀ Y ∈ G, ∀ c, cdist H Y c = cdist H Y1 c := fun Y hY c =>
    congrFun (congrArg Prod.snd (hprof Y hY)) c
  -- permuted family
  have hlogG' : logc (G.image (permM σ τ)) = logc G := logc_image_inj G (permM_injective σ τ)
  have hG'ne : (G.image (permM σ τ)).Nonempty := ⟨permM σ τ Y1, Finset.mem_image_of_mem _ hY1⟩
  have hrec := rec_bound hB1 hB hn (permM σ τ H) a b ha_anti hb_anti n le_rfl
    (G.image (permM σ τ)) hG'ne
    (by
      intro Y' hY'
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
      exact isHadamard_permM σ τ (hmemF Y hY))
    (by
      intro Y' hY' i
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
      rw [rdist_permM, hrowEq Y hY, ha]
      exact le_of_eq (extN_apply (fun i => rdist H Y1 (σ i)) i).symm)
    (by
      intro Y' hY' c
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
      rw [cdist_permM, hcolEq Y hY, hb]
      exact le_of_eq (extN_apply (fun c => cdist H Y1 (τ c)) c).symm)
    (by
      intro Y' _ Y'' _ i c hic
      exfalso
      rcases hic with h | h
      · exact absurd i.2 (not_lt.mpr h)
      · exact absurd c.2 (not_lt.mpr h))
  -- the sums of distances
  have hsumA : ∑ i ∈ range n, a i = hdist H Y1 := by
    rw [ha]
    calc ∑ i ∈ range n, extN (fun i => rdist H Y1 (σ i)) i = ∑ i, rdist H Y1 (σ i) :=
          sum_range_extN _
      _ = ∑ i, rdist H Y1 i := Equiv.sum_comp σ (fun i => rdist H Y1 i)
      _ = hdist H Y1 := (hdist_eq_rows H Y1).symm
  have hsumB : ∑ i ∈ range n, b i = hdist H Y1 := by
    rw [hb]
    calc ∑ i ∈ range n, extN (fun c => cdist H Y1 (τ c)) i = ∑ c, cdist H Y1 (τ c) :=
          sum_range_extN _
      _ = ∑ c, cdist H Y1 c := Equiv.sum_comp τ (fun c => cdist H Y1 c)
      _ = hdist H Y1 := (hdist_eq_cols H Y1).symm
  have hhalf : (n + 1) / 2 ≤ n := by omega
  have hFa : Fa a n ≤ (d : ℝ) := by
    have h1 := Fa_le_sum a n n hhalf
    have h2 : ∑ i ∈ range n, (a i : ℝ) = ((∑ i ∈ range n, a i : ℕ) : ℝ) := by first | exact (Nat.cast_sum _ _).symm | (push_cast; first | rfl | skip)
    rw [h2, hsumA] at h1
    have h3 : (hdist H Y1 : ℝ) ≤ d := by exact_mod_cast hY1d
    linarith
  have hFb : Fa b n ≤ (d : ℝ) := by
    have h1 := Fa_le_sum b n n hhalf
    have h2 : ∑ i ∈ range n, (b i : ℝ) = ((∑ i ∈ range n, b i : ℕ) : ℝ) := by first | exact (Nat.cast_sum _ _).symm | (push_cast; first | rfl | skip)
    rw [h2, hsumB] at h1
    have h3 : (hdist H Y1 : ℝ) ≤ d := by exact_mod_cast hY1d
    linarith
  have hnum : 24 * B * (Fa a n + Fa b n) ≤ 24 * B * (2 * d) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) hB0)
  have hdiv : 24 * B * (Fa a n + Fa b n) / Real.log n ≤ 48 * B * d / Real.log n := by
    have e : 48 * B * (d : ℝ) = 24 * B * (2 * d) := by ring
    rw [e, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hnum (inv_nonneg.2 hx.le)
  rw [hlogG'] at hrec
  linarith

end LocalCount.L4
