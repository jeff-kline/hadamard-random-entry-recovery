import LocalCount.Defs

/-!
# Distance (Lemma 5.1) -- helper lemmas

Route: as in the paper (projector onto the span of the differing rows), phrased with the
expansion `n x = ∑_j ⟨x, h_j⟩ h_j` and Parseval, so no orthogonal-projector API is needed.
-/

open Finset Matrix

noncomputable section
open Classical

namespace LocalCount
namespace L1

/-- The real `±1` entry. -/
def rs {n : ℕ} (H : SignMatrix n) (i c : Fin n) : ℝ := (sgn (H i c) : ℝ)

lemma rs_sq {n : ℕ} (H : SignMatrix n) (i c : Fin n) : rs H i c ^ 2 = 1 := by
  unfold rs sgn
  cases H i c <;> simp

lemma sq_diff (a b : Bool) :
    ((sgn a : ℝ) - sgn b) ^ 2 = if a ≠ b then 4 else 0 := by
  cases a <;> cases b <;> simp [sgn] <;> norm_num

lemma row_orth {n : ℕ} {H : SignMatrix n} (hH : IsHadamard H) (i j : Fin n) :
    ∑ k, rs H i k * rs H j k = if i = j then (n : ℝ) else 0 := by
  have h := congrArg (Int.cast : ℤ → ℝ) (hH i j)
  push_cast at h
  exact h

/-- The real matrix of `H`. -/
def rmat {n : ℕ} (H : SignMatrix n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i c => rs H i c

lemma col_orth {n : ℕ} {H : SignMatrix n} (hH : IsHadamard H) (c c' : Fin n) :
    ∑ i, rs H i c * rs H i c' = if c = c' then (n : ℝ) else 0 := by
  by_cases hn : n = 0
  · subst hn; exact c.elim0
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hAA : rmat H * (rmat H)ᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      rmat, Matrix.of_apply, smul_eq_mul]
    rw [row_orth hH i j]
    by_cases hij : i = j <;> simp [hij]
  have h1 : rmat H * ((n : ℝ)⁻¹ • (rmat H)ᵀ) = 1 := by
    rw [Matrix.mul_smul, hAA, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have h2 : ((n : ℝ)⁻¹ • (rmat H)ᵀ) * rmat H = 1 := by
    first
      | exact mul_eq_one_comm.mp h1
      | exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h1
  rw [Matrix.smul_mul] at h2
  have h3 : (rmat H)ᵀ * rmat H = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    calc (rmat H)ᵀ * rmat H = (n : ℝ) • ((n : ℝ)⁻¹ • ((rmat H)ᵀ * rmat H)) := by
          rw [smul_smul, mul_inv_cancel₀ hn', one_smul]
      _ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [h2]
  have h4 := congrFun (congrFun h3 c) c'
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    rmat, Matrix.of_apply, smul_eq_mul] at h4
  rw [h4]
  split_ifs <;> simp

lemma hdist_eq {n : ℕ} (H Y : SignMatrix n) :
    hdist H Y = ∑ i, (univ.filter fun c => H i c ≠ Y i c).card := by
  unfold hdist
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.card_filter]

/-- Key row estimate: if the row `i` differs, `n ≤ r * k_i`. -/
lemma row_key {n : ℕ} {H Y : SignMatrix n} (hH : IsHadamard H) (hY : IsHadamard Y)
    (hn : 0 < n) (i : Fin n) (hi : H i ≠ Y i) :
    n ≤ (univ.filter fun j => H j ≠ Y j).card * (univ.filter fun c => H i c ≠ Y i c).card := by
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = univ.filter fun j => H j ≠ Y j := ⟨_, rfl⟩
  rw [← hR]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun c => rs H i c - rs Y i c
  let a : Fin n → ℝ := fun j => ∑ c, x c * rs H j c
  have ha0 : ∀ j, j ∉ R → a j = 0 := by
    intro j hj
    rw [hR, Finset.mem_filter] at hj
    have hj' : H j = Y j := by
      by_contra h
      exact hj ⟨Finset.mem_univ _, h⟩
    have hrow : ∀ c, rs H j c = rs Y j c := fun c => by unfold rs; rw [hj']
    have e : a j = (∑ c, rs H i c * rs H j c) - ∑ c, rs Y i c * rs Y j c := by
      show ∑ c, (rs H i c - rs Y i c) * rs H j c = _
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro c _
      rw [hrow c]; ring
    rw [e, row_orth hH, row_orth hY]
    simp
  have parseval : ∑ j, a j ^ 2 = n * ∑ c, x c ^ 2 := by
    have h1 : ∀ j, a j ^ 2 = ∑ c, ∑ c', (x c * x c') * (rs H j c * rs H j c') := by
      intro j
      show (∑ c, x c * rs H j c) ^ 2 = _
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro c' _
      ring
    calc ∑ j, a j ^ 2
        = ∑ j, ∑ c, ∑ c', (x c * x c') * (rs H j c * rs H j c') :=
          Finset.sum_congr rfl (fun j _ => h1 j)
      _ = ∑ c, ∑ j, ∑ c', (x c * x c') * (rs H j c * rs H j c') := Finset.sum_comm
      _ = ∑ c, ∑ c', ∑ j, (x c * x c') * (rs H j c * rs H j c') :=
          Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
      _ = ∑ c, ∑ c', (x c * x c') * (if c = c' then (n : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro c _
          apply Finset.sum_congr rfl; intro c' _
          rw [← Finset.mul_sum, col_orth hH c c']
      _ = n * ∑ c, x c ^ 2 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro c _
          rw [Finset.sum_eq_single c
            (fun c' _ hc' => by rw [if_neg (Ne.symm hc'), mul_zero])
            (fun h => absurd (Finset.mem_univ c) h), if_pos rfl]
          ring
  have expand : ∀ c, ∑ j, a j * rs H j c = n * x c := by
    intro c
    calc ∑ j, a j * rs H j c
        = ∑ j, ∑ c', x c' * (rs H j c' * rs H j c) := by
          apply Finset.sum_congr rfl; intro j _
          show (∑ c', x c' * rs H j c') * rs H j c = _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro c' _
          ring
      _ = ∑ c', ∑ j, x c' * (rs H j c' * rs H j c) := Finset.sum_comm
      _ = ∑ c', x c' * (if c' = c then (n : ℝ) else 0) := by
          apply Finset.sum_congr rfl; intro c' _
          rw [← Finset.mul_sum, col_orth hH c' c]
      _ = n * x c := by
          rw [Finset.sum_eq_single c
            (fun c' _ hc' => by rw [if_neg hc', mul_zero])
            (fun h => absurd (Finset.mem_univ c) h), if_pos rfl]
          ring
  have cs : ∀ c, (n * x c) ^ 2 ≤ (R.card : ℝ) * (n * ∑ c', x c' ^ 2) := by
    intro c
    have hsubA : ∑ j ∈ R, a j * rs H j c = ∑ j, a j * rs H j c :=
      Finset.sum_subset (Finset.subset_univ R) (fun j _ hj => by rw [ha0 j hj, zero_mul])
    have hsubB : ∑ j ∈ R, a j ^ 2 = ∑ j, a j ^ 2 :=
      Finset.sum_subset (Finset.subset_univ R) (fun j _ hj => by rw [ha0 j hj]; ring)
    have h := Finset.sum_mul_sq_le_sq_mul_sq R (fun j => a j * rs H j c) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    have e2 : ∑ j ∈ R, (a j * rs H j c) ^ 2 = ∑ j ∈ R, a j ^ 2 :=
      Finset.sum_congr rfl (fun j _ => by rw [mul_pow, rs_sq, mul_one])
    rw [e2, hsubB, parseval, hsubA, expand c] at h
    calc (n * x c) ^ 2 ≤ (n * ∑ c', x c' ^ 2) * (R.card : ℝ) := h
      _ = (R.card : ℝ) * (n * ∑ c', x c' ^ 2) := by ring
  -- a differing column
  obtain ⟨c, hc⟩ : ∃ c, H i c ≠ Y i c := by
    by_contra h
    push_neg at h
    exact hi (funext h)
  have hx2 : ∀ c', x c' ^ 2 = if H i c' ≠ Y i c' then 4 else 0 := fun c' => sq_diff (H i c') (Y i c')
  have hsum : ∑ c', x c' ^ 2 = 4 * ((univ.filter fun c' => H i c' ≠ Y i c').card : ℝ) := by
    simp only [hx2]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hxc : x c ^ 2 = 4 := by rw [hx2, if_pos hc]
  have hcs := cs c
  rw [mul_pow, hxc, hsum] at hcs
  have key : (n : ℝ) ≤ (R.card : ℝ) * ((univ.filter fun c' => H i c' ≠ Y i c').card : ℝ) := by
    have : (n : ℝ) * (n * 4) ≤ n * (R.card * (4 * ((univ.filter fun c' => H i c' ≠ Y i c').card : ℝ))) := by
      nlinarith [hcs]
    have h2 := le_of_mul_le_mul_left this hnpos
    nlinarith [h2]
  exact_mod_cast key

/-- **Lemma 5.1.** -/
theorem dist_ge_aux {n : ℕ} {H Y : SignMatrix n} (hH : IsHadamard H) (hY : IsHadamard Y)
    (hne : H ≠ Y) : n ≤ hdist H Y := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      exact absurd (Subsingleton.elim H Y) hne
    · exact h
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin n), R = univ.filter fun j => H j ≠ Y j := ⟨_, rfl⟩
  have hRne : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne
    funext j
    by_contra hj
    have : j ∈ R := by rw [hR]; simp [hj]
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)
  have hrpos : 0 < R.card := Finset.card_pos.mpr hRne
  have hk : ∀ i ∈ R, n ≤ R.card * (univ.filter fun c => H i c ≠ Y i c).card := by
    intro i hi
    rw [hR, Finset.mem_filter] at hi
    have := row_key hH hY hn i hi.2
    rw [← hR] at this
    exact this
  have h1 : ∑ i ∈ R, n ≤ ∑ i ∈ R, R.card * (univ.filter fun c => H i c ≠ Y i c).card :=
    Finset.sum_le_sum hk
  rw [Finset.sum_const, ← Finset.mul_sum, smul_eq_mul] at h1
  have h2 : n ≤ ∑ i ∈ R, (univ.filter fun c => H i c ≠ Y i c).card :=
    Nat.le_of_mul_le_mul_left h1 hrpos
  rw [hdist_eq]
  exact le_trans h2 (Finset.sum_le_sum_of_subset (Finset.subset_univ R))

end L1
end LocalCount
