import LocalCount.L4.Contracts
import LocalCount.L4.Perm

/-!
# The rectangular strip lemma (plan D2)

A family of matrices, all with orthogonal rows (after the evaluation map `ev`), agreeing with a
reference `Y0` off a set of columns `c`, has its `t × w` strip (rows `r`, columns `c`) realizing a
row problem with a common Gram matrix. `RowsBound` bounds the log size of the set of strips; a
largest fibre then fixes the strip.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

lemma sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

lemma sgn_inj {a b : Bool} (h : sgn a = sgn b) : a = b := by
  cases a <;> cases b <;>
    first
      | rfl
      | (exfalso; revert h; decide)
      | (exfalso; simp [sgn] at h)

lemma sum_split {n w : ℕ} (c : Fin w → Fin n) (hc : Function.Injective c) (f : Fin n → ℤ) :
    ∑ x, f x = ∑ k, f (c k) + ∑ x ∈ (univ.image c)ᶜ, f x := by
  have h1 : ∑ x ∈ univ.image c, f x = ∑ k, f (c k) := by
    first
      | exact Finset.sum_image (fun x _ y _ h => hc h)
      | exact Finset.sum_image (hc.injOn)
  have h2 := Finset.sum_add_sum_compl (univ.image c) f
  rw [← h1]
  exact h2.symm

/-- The strip map. -/
def stripMap {n t w : ℕ} {α : Type*} (ev : α → SignMatrix n) (r : Fin t → Fin n)
    (c : Fin w → Fin n) (Y : α) : Fin t → Level.IVec w :=
  fun i k => sgn (ev Y (r i) (c k))

/-- The common Gram matrix of a strip. -/
def stripG {n t w : ℕ} (Y0 : SignMatrix n) (r : Fin t → Fin n) (c : Fin w → Fin n) :
    Fin t → Fin t → ℤ :=
  fun i j => (if r i = r j then (n : ℤ) else 0) -
    ∑ x ∈ (univ.image c)ᶜ, sgn (Y0 (r i) x) * sgn (Y0 (r j) x)

lemma stripG_symm {n t w : ℕ} (Y0 : SignMatrix n) (r : Fin t → Fin n) (c : Fin w → Fin n)
    (i j : Fin t) : stripG Y0 r c i j = stripG Y0 r c j i := by
  unfold stripG
  have hs : ∑ x ∈ (univ.image c)ᶜ, sgn (Y0 (r i) x) * sgn (Y0 (r j) x) =
      ∑ x ∈ (univ.image c)ᶜ, sgn (Y0 (r j) x) * sgn (Y0 (r i) x) :=
    Finset.sum_congr rfl (fun x _ => mul_comm _ _)
  rw [hs]
  by_cases h : r i = r j
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (Ne.symm h)]

/-- The row problem of a strip, with cap `min u w`, assuming it is positive. -/
def stripProblem {n t w : ℕ} (Hc Y0 : SignMatrix n) (r : Fin t → Fin n) (c : Fin w → Fin n)
    (hw : 2 ≤ w) (ht : t ≤ w) (u : ℕ) (hu1 : 1 ≤ min u w) : Level.RowProblem w t where
  G := stripG Y0 r c
  h := fun i k => sgn (Hc (r i) (c k))
  u := min u w
  two_le_m := hw
  t_le_m := ht
  G_symm := stripG_symm Y0 r c
  h_sign := fun i k => sgn_cases _
  one_le_u := hu1

lemma strip_log {α : Type*} {n t w : ℕ} {B : ℝ} (hB1 : 1 ≤ B) (hB : RowsBound B)
    (ev : α → SignMatrix n) (F : Finset α) (hort : ∀ Y ∈ F, IsHadamard (ev Y))
    (Hc Y0 : SignMatrix n) (r : Fin t → Fin n) (c : Fin w → Fin n)
    (hc : Function.Injective c)
    (hag : ∀ Y ∈ F, ∀ i x, (∀ k, c k ≠ x) → ev Y (r i) x = Y0 (r i) x)
    (hw : 2 ≤ w) (ht : t ≤ w) (u : ℕ)
    (hu : ∀ Y ∈ F, ∀ i, (univ.filter fun k => Hc (r i) (c k) ≠ ev Y (r i) (c k)).card ≤ u) :
    logc (F.image (stripMap ev r c)) ≤
      B * ((w : ℝ) * u / Real.log w + (w : ℝ) ^ ((39 : ℝ) / 20)) := by
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hlogw : 0 < Real.log w := Real.log_pos (by exact_mod_cast (by omega : 1 < w))
  have hrhs : 0 ≤ B * ((w : ℝ) * u / Real.log w + (w : ℝ) ^ ((39 : ℝ) / 20)) :=
    mul_nonneg (by linarith)
      (add_nonneg (div_nonneg (mul_nonneg hw0.le (Nat.cast_nonneg _)) hlogw.le)
        (Real.rpow_nonneg hw0.le _))
  by_cases hu0 : min u w = 0
  · have hu0' : u = 0 := by omega
    have hfix : ∀ Y ∈ F, ∀ i k, Hc (r i) (c k) = ev Y (r i) (c k) := by
      intro Y hY i k
      by_contra hne
      have hmem : k ∈ univ.filter fun k => Hc (r i) (c k) ≠ ev Y (r i) (c k) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have h1 := hu Y hY i
      rw [hu0'] at h1
      have h2 := Finset.card_pos.mpr ⟨k, hmem⟩
      omega
    have hone : (F.image (stripMap ev r c)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA A' hA'
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.mp hA'
      funext i k
      show sgn (ev Y (r i) (c k)) = sgn (ev Y' (r i) (c k))
      rw [← hfix Y hY i k, ← hfix Y' hY' i k]
    calc logc (F.image (stripMap ev r c)) ≤ Real.log 1 :=
          logc_le_of_card_le (by exact_mod_cast hone) le_rfl
      _ = 0 := Real.log_one
      _ ≤ _ := hrhs
  · have hu1 : 1 ≤ min u w := Nat.pos_of_ne_zero hu0
    have hreal : ∀ A ∈ F.image (stripMap ev r c),
        Level.IsRealization (stripProblem Hc Y0 r c hw ht u hu1) A := by
      intro A hA
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hA
      refine ⟨fun i k => sgn_cases _, ?_, ?_⟩
      · intro i j
        have h1 := hort Y hY (r i) (r j)
        have h3 : ∑ x, sgn (ev Y (r i) x) * sgn (ev Y (r j) x) =
            ∑ k, sgn (ev Y (r i) (c k)) * sgn (ev Y (r j) (c k)) +
              ∑ x ∈ (univ.image c)ᶜ, sgn (ev Y (r i) x) * sgn (ev Y (r j) x) :=
          sum_split c hc (fun x => sgn (ev Y (r i) x) * sgn (ev Y (r j) x))
        have h2 : ∑ x ∈ (univ.image c)ᶜ, sgn (ev Y (r i) x) * sgn (ev Y (r j) x) =
            ∑ x ∈ (univ.image c)ᶜ, sgn (Y0 (r i) x) * sgn (Y0 (r j) x) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' : ∀ k, c k ≠ x := by
            intro k hk
            apply (Finset.mem_compl.mp hx)
            exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩
          rw [hag Y hY i x hx', hag Y hY j x hx']
        show ∑ k, sgn (ev Y (r i) (c k)) * sgn (ev Y (r j) (c k)) = stripG Y0 r c i j
        first
          | (unfold stripG; linarith)
          | (simp only [stripG]; linarith)
      · intro i
        show (univ.filter fun k => sgn (ev Y (r i) (c k)) ≠ sgn (Hc (r i) (c k))).card ≤ min u w
        apply le_min
        · refine le_trans (Finset.card_le_card ?_) (hu Y hY i)
          intro k hk
          rw [Finset.mem_filter] at hk ⊢
          exact ⟨hk.1, fun h => hk.2 (congrArg sgn h.symm)⟩
        · simpa using Finset.card_filter_le (univ : Finset (Fin w))
            (fun k => sgn (ev Y (r i) (c k)) ≠ sgn (Hc (r i) (c k)))
    have hmain := hB (stripProblem Hc Y0 r c hw ht u hu1) (min_le_right u w) _ hreal
    have hu_eq : (stripProblem Hc Y0 r c hw ht u hu1).u = min u w := rfl
    rw [hu_eq] at hmain
    have hcast : ((min u w : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast min_le_left u w
    have hdiv : (w : ℝ) * ((min u w : ℕ) : ℝ) / Real.log w ≤ (w : ℝ) * u / Real.log w := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast hw0.le)
        (inv_nonneg.2 hlogw.le)
    refine le_trans hmain ?_
    exact mul_le_mul_of_nonneg_left (add_le_add_right hdiv _) (by linarith)

/-- Strip step: a largest fibre of the strip map. -/
lemma strip_step {α : Type*} {n t w : ℕ} {B : ℝ} (hB1 : 1 ≤ B) (hB : RowsBound B)
    (ev : α → SignMatrix n) (F : Finset α) (hF : F.Nonempty)
    (hort : ∀ Y ∈ F, IsHadamard (ev Y))
    (Hc Y0 : SignMatrix n) (r : Fin t → Fin n) (c : Fin w → Fin n)
    (hc : Function.Injective c)
    (hag : ∀ Y ∈ F, ∀ i x, (∀ k, c k ≠ x) → ev Y (r i) x = Y0 (r i) x)
    (hw : 2 ≤ w) (ht : t ≤ w) (u : ℕ)
    (hu : ∀ Y ∈ F, ∀ i, (univ.filter fun k => Hc (r i) (c k) ≠ ev Y (r i) (c k)).card ≤ u) :
    ∃ G : Finset α, G ⊆ F ∧ G.Nonempty ∧
      (∀ Y ∈ G, ∀ Y' ∈ G, ∀ i k, ev Y (r i) (c k) = ev Y' (r i) (c k)) ∧
      logc F ≤ logc G + B * ((w : ℝ) * u / Real.log w + (w : ℝ) ^ ((39 : ℝ) / 20)) := by
  obtain ⟨G, hGF, hGne, hconst, hlog⟩ := fibre_log F hF (stripMap ev r c)
  refine ⟨G, hGF, hGne, ?_, ?_⟩
  · intro Y hY Y' hY' i k
    have h := hconst Y hY Y' hY'
    have h2 : sgn (ev Y (r i) (c k)) = sgn (ev Y' (r i) (c k)) :=
      congrFun (congrFun h i) k
    exact sgn_inj h2
  · have := strip_log hB1 hB ev F hort Hc Y0 r c hc hag hw ht u hu
    linarith

end LocalCount.L4
