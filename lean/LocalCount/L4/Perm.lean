import LocalCount.L1.Distance
import LocalCount.L4.Fibre

/-!
# Permutations, transposition and distance profiles (plan D1)
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

/-- Reindex rows by `σ` and columns by `τ`. -/
def permM {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (Y : SignMatrix n) : SignMatrix n :=
  fun i c => Y (σ i) (τ c)

/-- Transpose. -/
def transM {n : ℕ} (Y : SignMatrix n) : SignMatrix n := fun i c => Y c i

/-- Number of entries in row `i` where `Y` differs from `H`. -/
def rdist {n : ℕ} (H Y : SignMatrix n) (i : Fin n) : ℕ :=
  (univ.filter fun c => H i c ≠ Y i c).card

/-- Number of entries in column `c` where `Y` differs from `H`. -/
def cdist {n : ℕ} (H Y : SignMatrix n) (c : Fin n) : ℕ :=
  (univ.filter fun i => H i c ≠ Y i c).card

lemma permM_injective {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Function.Injective (permM σ τ) := by
  intro Y Y' h
  funext i c
  have := congrFun (congrFun h (σ.symm i)) (τ.symm c)
  simpa [permM] using this

lemma isHadamard_permM {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {Y : SignMatrix n}
    (hY : IsHadamard Y) : IsHadamard (permM σ τ Y) := by
  intro i j
  have h := hY (σ i) (σ j)
  have e : (∑ k, sgn (permM σ τ Y i k) * sgn (permM σ τ Y j k)) =
      ∑ k, sgn (Y (σ i) k) * sgn (Y (σ j) k) :=
    Equiv.sum_comp τ (fun k => sgn (Y (σ i) k) * sgn (Y (σ j) k))
  rw [e, h]
  simp

lemma col_orth_int {n : ℕ} {Y : SignMatrix n} (hY : IsHadamard Y) (c c' : Fin n) :
    ∑ i, sgn (Y i c) * sgn (Y i c') = if c = c' then (n : ℤ) else 0 := by
  have h := L1.col_orth hY c c'
  have h2 : ((∑ i, sgn (Y i c) * sgn (Y i c') : ℤ) : ℝ) =
      ((if c = c' then (n : ℤ) else 0 : ℤ) : ℝ) := by
    push_cast
    simpa [L1.rs] using h
  first
    | exact Int.cast_injective h2
    | exact_mod_cast h2

lemma isHadamard_transM {n : ℕ} {Y : SignMatrix n} (hY : IsHadamard Y) :
    IsHadamard (transM Y) := by
  intro i j
  exact col_orth_int hY i j

lemma rdist_le {n : ℕ} (H Y : SignMatrix n) (i : Fin n) : rdist H Y i ≤ n := by
  unfold rdist
  simpa using Finset.card_filter_le (univ : Finset (Fin n)) (fun c => H i c ≠ Y i c)

lemma cdist_le {n : ℕ} (H Y : SignMatrix n) (c : Fin n) : cdist H Y c ≤ n := by
  unfold cdist
  simpa using Finset.card_filter_le (univ : Finset (Fin n)) (fun i => H i c ≠ Y i c)

lemma hdist_eq_rows {n : ℕ} (H Y : SignMatrix n) : hdist H Y = ∑ i, rdist H Y i := by
  rw [L1.hdist_eq]
  first | rfl | skip

lemma hdist_eq_cols {n : ℕ} (H Y : SignMatrix n) : hdist H Y = ∑ c, cdist H Y c := by
  unfold hdist cdist
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.card_filter]

lemma rdist_permM {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (H Y : SignMatrix n) (i : Fin n) :
    rdist (permM σ τ H) (permM σ τ Y) i = rdist H Y (σ i) := by
  unfold rdist permM
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp τ (fun c => if H (σ i) c ≠ Y (σ i) c then 1 else 0)

lemma cdist_permM {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (H Y : SignMatrix n) (c : Fin n) :
    cdist (permM σ τ H) (permM σ τ Y) c = cdist H Y (τ c) := by
  unfold cdist permM
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp σ (fun i => if H i (τ c) ≠ Y i (τ c) then 1 else 0)

lemma exists_sort {n : ℕ} (f : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → f (σ j) ≤ f (σ i) := by
  refine ⟨Tuple.sort (fun i => -(f i : ℤ)), fun i j hij => ?_⟩
  have h := Tuple.monotone_sort (fun i => -(f i : ℤ)) hij
  first
    | (simp only [Function.comp_apply] at h; omega)
    | omega
    | (simp at h; omega)

/-- Extension of a vector to `ℕ → ℕ` by zeros. -/
def extN {n : ℕ} (f : Fin n → ℕ) (i : ℕ) : ℕ := if h : i < n then f ⟨i, h⟩ else 0

lemma extN_apply {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : extN f i.val = f i := by
  unfold extN
  rw [dif_pos i.2]

lemma extN_antitone {n : ℕ} (f : Fin n → ℕ) (hf : ∀ i j : Fin n, i ≤ j → f j ≤ f i) :
    Antitone (extN f) := by
  intro i j hij
  by_cases hj : j < n
  · have hi : i < n := lt_of_le_of_lt hij hj
    have := hf ⟨i, hi⟩ ⟨j, hj⟩ hij
    unfold extN
    rw [dif_pos hi, dif_pos hj]
    exact this
  · unfold extN
    rw [dif_neg hj]
    exact Nat.zero_le _

lemma sum_range_extN {n : ℕ} (f : Fin n → ℕ) : ∑ i ∈ range n, extN f i = ∑ i, f i := by
  rw [Finset.sum_range]
  exact Finset.sum_congr rfl (fun i _ => extN_apply f i)

end LocalCount.L4
