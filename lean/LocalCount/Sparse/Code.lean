import Mathlib
import LocalCount.Defs
import LocalCount.L1.Distance
import LocalCount.Sparse.Chernoff
import LocalCount.Sparse.Guess
import LocalCount.Sparse.Binom
import LocalCount.Sparse.Pass

/-!
# The code of Proposition 5.2 and its decoder

A Hadamard matrix `Y` within distance `d` of `H` is encoded by: the heavy rows, the sampled
row and column indices, the sampled entries (as changes from `H`), and the error positions of
the two passes of the sampled rule. The decoder is the same function for every `Y`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace Sparse

abbrev CodeT (n s : ℕ) :=
  Finset (Fin n) × (Fin s → Fin n) × (Fin s → Fin n) × Finset (Fin s × Fin n) ×
    Finset (Fin s × Fin n) × Finset (Cell n) × Finset (Cell n)

/-- Rows of `Y` differing from `H` in more than `T` entries. -/
def heavy {n : ℕ} (T : ℕ) (H Y : SignMatrix n) : Finset (Fin n) :=
  univ.filter fun i => T < rowCh Y H i

/-- `H` with the nonheavy rows replaced by those of `Y`. -/
def Hp {n : ℕ} (T : ℕ) (H Y : SignMatrix n) : SignMatrix n :=
  fun i c => if i ∈ heavy T H Y then H i c else Y i c

/-- The code of `Y` for the samples `J` (rows) and `K` (columns). -/
def codeOf {n s : ℕ} (T : ℕ) (H Y : SignMatrix n) (J K : Fin s → Fin n) : CodeT n s :=
  (heavy T H Y, J, K, PP J Y H, PP K (fun a b => Y b a) (fun a b => H b a),
    EE J Y H (heavy T H Y), EE K (fun a b => Y b a) (fun a b => Hp T H Y b a) ∅)

/-- The decoder. -/
def decode {n s : ℕ} (H : SignMatrix n) (c : CodeT n s) : SignMatrix n :=
  fun r col =>
    stepDec (fun a b => H b a) (fun a b => stepDec H H c.2.1 c.2.2.2.1 c.2.2.2.2.2.1 c.1 b a)
      c.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2.2 ∅ col r

lemma decode_codeOf {n s : ℕ} (T : ℕ) (H Y : SignMatrix n) (J K : Fin s → Fin n) :
    decode H (codeOf T H Y J K) = Y := by
  have h1 : ∀ b a, stepDec H H J (PP J Y H) (EE J Y H (heavy T H Y)) (heavy T H Y) b a
      = Hp T H Y b a := by
    intro b a
    exact Eq.trans (stepDec_eq H H Y J (heavy T H Y) b a) rfl
  have h2 : (fun a b => stepDec H H J (PP J Y H) (EE J Y H (heavy T H Y)) (heavy T H Y) b a)
      = (fun a b => Hp T H Y b a) := by
    funext a b
    exact h1 b a
  funext r col
  unfold decode codeOf
  dsimp only
  rw [h2, stepDec_eq]
  simp

lemma heavy_card_le {n : ℕ} (T d : ℕ) (H Y : SignMatrix n) (hTd : d ≤ T * T)
    (hd : ∑ i, rowCh Y H i ≤ d) : (heavy T H Y).card ≤ T := by
  have h1 : (heavy T H Y).card • (T + 1) ≤ ∑ i ∈ heavy T H Y, rowCh Y H i :=
    Finset.card_nsmul_le_sum _ _ _ (fun i hi => by
      have := (Finset.mem_filter.mp hi).2
      omega)
  have h2 : ∑ i ∈ heavy T H Y, rowCh Y H i ≤ ∑ i, rowCh Y H i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [smul_eq_mul] at h1
  by_contra hcon
  push_neg at hcon
  have h3 : (T + 1) * (T + 1) ≤ (heavy T H Y).card * (T + 1) := Nat.mul_le_mul_right _ hcon
  nlinarith [h1, h2, hd, hTd, h3]

lemma sum_rowCh_le_hdist {n : ℕ} (H Y : SignMatrix n) :
    ∑ i, rowCh Y H i = hdist H Y := by
  rw [sum_rowCh_eq]
  unfold hdist
  congr 1
  exact Finset.filter_congr (fun p _ => ne_comm)

/-- A good sample exists for one pass. -/
lemma good_seq {n : ℕ} (hn : 0 < n) (X R0 R1 : SignMatrix n) (hX : Orth X)
    (skip : Finset (Fin n)) (d s T : ℕ) (hd1 : 1 ≤ d) (hs : 1 ≤ s) (hT : 1 ≤ T)
    (hsum : ∑ i, rowCh X R0 i ≤ d)
    (hrow : ∀ i, i ∉ skip → rowCh X R1 i ≤ T)
    (herr : Real.exp (-((s : ℝ) / (16 * T))) ≤ ((d : ℝ) / (n : ℝ) ^ 2) ^ 2) :
    ∃ J : Fin s → Fin n, ((PP J X R0).card : ℝ) ≤ 4 * s * d / n ∧
      ((EE J X R1 skip).card : ℝ) ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
  have hsum' : ((∑ i, rowCh X R0 i : ℕ) : ℝ) ≤ d := by exact_mod_cast hsum
  have hP := sum_PP_le hn s hs X R0 d hsum'
  have hE := sum_EE_le hn hX R1 skip s (by omega) T hT hrow
  have hnT : 0 < (n : ℝ) ^ s := pow_pos hn' s
  refine exists_good_seq hn s (fun J => ((PP J X R0).card : ℝ))
    (fun J => ((EE J X R1 skip).card : ℝ)) (fun J => Nat.cast_nonneg _)
    (fun J => Nat.cast_nonneg _) (4 * s * d / n) (8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2)
    (div_pos (mul_pos (mul_pos (by norm_num) hsR) hdR) hn')
    (div_pos (mul_pos (by norm_num) (pow_pos hdR 2)) (pow_pos hn' 2)) ?_ ?_
  · calc ∑ J : Fin s → Fin n, ((PP J X R0).card : ℝ)
        ≤ (n : ℝ) ^ s * ((s : ℝ) * d / n) := hP
      _ = (n : ℝ) ^ s * (4 * s * d / n) / 4 := by ring
  · calc ∑ J : Fin s → Fin n, ((EE J X R1 skip).card : ℝ)
        ≤ (n : ℝ) ^ 2 * (2 * ((n : ℝ) ^ s * Real.exp (-((s : ℝ) / (16 * T))))) := hE
      _ ≤ (n : ℝ) ^ 2 * (2 * ((n : ℝ) ^ s * (((d : ℝ) / (n : ℝ) ^ 2) ^ 2))) := by gcongr
      _ = (n : ℝ) ^ s * (8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2) / 4 := by
          first | (field_simp; done) | (field_simp; ring)

/-- The box of codes. -/
def boxF (n s T kP kB : ℕ) : Finset (CodeT n s) :=
  capSets (univ : Finset (Fin n)) T ×ˢ ((univ : Finset (Fin s → Fin n)) ×ˢ
    ((univ : Finset (Fin s → Fin n)) ×ˢ (capSets (univ : Finset (Fin s × Fin n)) kP ×ˢ
      (capSets (univ : Finset (Fin s × Fin n)) kP ×ˢ (capSets (univ : Finset (Cell n)) kB ×ˢ
        capSets (univ : Finset (Cell n)) kB)))))

lemma mem_capSets_univ {α : Type*} [Fintype α] (X : Finset α) (k : ℕ) (h : X.card ≤ k) :
    X ∈ capSets (univ : Finset α) k := by
  unfold capSets
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.subset_univ _, h⟩

/-- Every nearby Hadamard matrix is in the box (with a good sample). -/
theorem count_le_box {n : ℕ} (hn : 0 < n) (H : SignMatrix n) (d s T : ℕ) (hd1 : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (hTd : d ≤ T * T)
    (herr : Real.exp (-((s : ℝ) / (16 * T))) ≤ ((d : ℝ) / (n : ℝ) ^ 2) ^ 2) :
    localCount H d ≤
      (boxF n s T ⌊4 * (s : ℝ) * d / n⌋₊ ⌊8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2⌋₊).card := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold localCount
  have hex : ∀ Y ∈ (hadamards n).filter (fun Y => hdist H Y ≤ d),
      ∃ JK : (Fin s → Fin n) × (Fin s → Fin n), codeOf T H Y JK.1 JK.2 ∈
        boxF n s T ⌊4 * (s : ℝ) * d / n⌋₊ ⌊8 * (d : ℝ) ^ 2 / (n : ℝ) ^ 2⌋₊ := by
    intro Y hY
    rw [Finset.mem_filter] at hY
    obtain ⟨hYh, hdY⟩ := hY
    have hHad : IsHadamard Y := by
      simp only [hadamards, Finset.mem_filter, Finset.mem_univ, true_and] at hYh
      exact hYh
    have hO : Orth Y := Orth.of_had hHad
    have hsumd : ∑ i, rowCh Y H i ≤ d := by rw [sum_rowCh_le_hdist]; exact hdY
    have hheavy : (heavy T H Y).card ≤ T := heavy_card_le T d H Y hTd hsumd
    obtain ⟨J, hJ1, hJ2⟩ := good_seq hn Y H H hO (heavy T H Y) d s T hd1 hs hT hsumd
      (fun i hi => by
        by_contra hc
        push_neg at hc
        exact hi (by unfold heavy; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc⟩))
      herr
    obtain ⟨K, hK1, hK2⟩ := good_seq hn (fun a b => Y b a) (fun a b => H b a)
      (fun a b => Hp T H Y b a) hO.transpose ∅ d s T hd1 hs hT
      (by rw [sum_rowCh_transpose]; exact hsumd)
      (fun c _ => by
        unfold rowCh
        refine le_trans (Finset.card_le_card ?_) hheavy
        intro t ht
        rw [Finset.mem_filter] at ht
        by_contra hnt
        refine ht.2 ?_
        show Y t c = Hp T H Y t c
        unfold Hp
        rw [if_neg hnt])
      herr
    refine ⟨(J, K), ?_⟩
    simp only [boxF, codeOf, Finset.mem_product]
    refine ⟨mem_capSets_univ _ _ hheavy, Finset.mem_univ _, Finset.mem_univ _,
      mem_capSets_univ _ _ (Nat.le_floor hJ1), mem_capSets_univ _ _ (Nat.le_floor hK1),
      mem_capSets_univ _ _ (Nat.le_floor hJ2), mem_capSets_univ _ _ (Nat.le_floor hK2)⟩
  choose! f hf using hex
  refine Finset.card_le_card_of_injOn (fun Y => codeOf T H Y (f Y).1 (f Y).2)
    (fun Y hY => hf Y hY) ?_
  intro Y _ Y' _ h
  have h' := congrArg (decode H) h
  simp only [decode_codeOf] at h'
  exact h'

end Sparse
end LocalCount
