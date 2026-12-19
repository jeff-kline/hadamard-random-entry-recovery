import LocalCount.L4.State
import LocalCount.Level.EntropyBounds

/-!
# The dense-sum bound without an opening (plan §3, first half)

* `Hk_le_l1` : `H_k(𝒞) ≤ log(3em/(ku))` for any lists, whenever `1 ≤ k` and `ku ≤ m`,
  by the `ℓ¹` count (`Entropy.log_card_l1_explicit`) and `‖y‖₁ ≤ ‖y‖₂²` for integer `y`.
* `logc_list_le` : every unanchored list satisfies `ℒ(𝒞_i) ≤ u H₁(𝒞)`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

open LocalCount.Level

variable {m t : ℕ}

lemma natAbs_le_sq (a : ℤ) : (a.natAbs : ℤ) ≤ a ^ 2 := by
  have h1 : (a.natAbs : ℤ) * a.natAbs = a * a := Int.natAbs_mul_self' a
  have h2 : a.natAbs ≤ a.natAbs * a.natAbs := Nat.le_mul_self _
  have h3 : (a.natAbs : ℤ) ≤ (a.natAbs : ℤ) * a.natAbs := by exact_mod_cast h2
  nlinarith

lemma l1_le_normSq (y : IVec m) : (Entropy.l1 y : ℤ) ≤ normSq y := by
  unfold Entropy.l1 normSq
  rw [Nat.cast_sum]
  exact Finset.sum_le_sum (fun i _ => natAbs_le_sq (y i))

lemma zero_mem_Zset (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m)) :
    (0 : IVec m) ∈ Zset P S C := by
  unfold Zset
  exact Finset.mem_insert_self _ _

lemma normSq_zero : normSq (0 : IVec m) = 0 := by
  simp [normSq]

lemma zero_mem_Ysums (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m))
    (k : ℕ) : (0 : IVec m) ∈ Ysums P S C k := by
  unfold Ysums
  refine Finset.mem_image.mpr ⟨⟨fun _ => true, fun _ => 0⟩, ?_, ?_⟩
  · unfold Level.reps
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(fun _ => true, fun _ => 0), ?_, rfl⟩, ?_⟩
    · rw [Finset.mem_product]
      refine ⟨?_, ?_⟩
      · rw [Fintype.mem_piFinset]; intro i; exact Finset.mem_univ _
      · rw [Fintype.mem_piFinset]; intro i; exact zero_mem_Zset P S C
    · have : normSq (Rep.val (⟨fun _ => true, fun _ => 0⟩ : Rep m k)) = 0 := by
        simp [Rep.val, normSq]
      rw [this]
      positivity
  · simp [Rep.val]

lemma card_Ysums_pos (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m))
    (k : ℕ) : (Ysums P S C k).Nonempty := ⟨0, zero_mem_Ysums P S C k⟩

lemma normSq_le_of_mem_Ysums {P : RowProblem m t} {S : Finset (Fin t)}
    {C : Fin t → Finset (IVec m)} {k : ℕ} {y : IVec m} (hy : y ∈ Ysums P S C k) :
    normSq y ≤ (k : ℤ) * P.u := by
  unfold Ysums at hy
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hy
  unfold Level.reps at hρ
  have := (Finset.mem_filter.mp hρ).2
  exact_mod_cast this

/-- The `ℓ¹` bound on the dense sums, for arbitrary lists. -/
lemma Hk_le_l1 (P : RowProblem m t) (S : Finset (Fin t)) (C : Fin t → Finset (IVec m))
    (k : ℕ) (hk : 1 ≤ k) (hw : k * P.u ≤ m) :
    Hk P S C k ≤ Real.log (3 * Real.exp 1 * m / ((k : ℝ) * P.u)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
  have hs0 : (0 : ℝ) < (k : ℝ) * P.u := mul_pos hk' hu'
  have hsN : (k : ℝ) * P.u ≤ m := by exact_mod_cast hw
  have hA : ∀ y ∈ Ysums P S C k, (Entropy.l1 y : ℝ) ≤ (k : ℝ) * P.u := by
    intro y hy
    have h1 := normSq_le_of_mem_Ysums hy
    have h2 := l1_le_normSq y
    have h3 : (Entropy.l1 y : ℤ) ≤ (k : ℤ) * P.u := le_trans h2 h1
    exact_mod_cast h3
  have hlog := Entropy.log_card_l1_explicit (Ysums P S C k) ((k : ℝ) * P.u) hA
    (card_Ysums_pos P S C k) hs0 hsN
  unfold Hk
  rw [div_le_iff₀ hs0]
  linarith

/-- The change vector of a sign vector has squared norm equal to its Hamming distance. -/
lemma normSq_chg {x h : IVec m} (hx : IsSign x) (hh : IsSign h) :
    normSq (chg x h) = (idist x h : ℤ) := by
  unfold normSq idist
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  have h1 := hx k
  have h2 := hh k
  have hc : chg x h k = (x k - h k) / 2 := rfl
  rw [hc]
  by_cases hk : x k ≠ h k
  · rw [if_pos hk]
    have : (x k - h k) / 2 = 1 ∨ (x k - h k) / 2 = -1 := by omega
    rcases this with e | e <;> simp [e]
  · rw [if_neg hk]
    have : (x k - h k) / 2 = 0 := by
      have hk' : x k = h k := not_not.mp hk
      omega
    simp [this]

lemma chg_inj {x x' h : IVec m} (hx : IsSign x) (hx' : IsSign x') (hh : IsSign h)
    (e : chg x h = chg x' h) : x = x' := by
  funext k
  have h1 := hx k
  have h2 := hx' k
  have h3 := hh k
  have e' : (x k - h k) / 2 = (x' k - h k) / 2 := congrFun e k
  omega

lemma sign_of_mem_signVecs {x : IVec m} (hx : x ∈ signVecs m) : IsSign x := by
  unfold signVecs at hx
  rw [Fintype.mem_piFinset] at hx
  intro i
  have := hx i
  simpa using this

/-- Every unanchored list has log size at most `u H₁`. -/
lemma logc_list_le (P : RowProblem m t) (S : Finset (Fin t)) (v : Fin t → IVec m)
    (C : Fin t → Finset (IVec m)) (hC : ∀ i, i ∉ S → C i ⊆ K P v S i) {i : Fin t} (hi : i ∉ S) :
    logc (C i) ≤ P.u * Hk P S C 1 := by
  have hu' : (0 : ℝ) < P.u := by exact_mod_cast P.one_le_u
  have hmem : ∀ x ∈ C i, chg x (P.h i) ∈ Ysums P S C 1 := by
    intro x hx
    have hxK := hC i hi hx
    simp only [K, Finset.mem_filter] at hxK
    obtain ⟨hxs, hxd, _⟩ := hxK
    have hsx := sign_of_mem_signVecs hxs
    have hnorm : normSq (chg x (P.h i)) ≤ (P.u : ℤ) := by
      rw [normSq_chg hsx (P.h_sign i)]
      exact_mod_cast hxd
    unfold Ysums
    refine Finset.mem_image.mpr ⟨⟨fun _ => true, fun _ => chg x (P.h i)⟩, ?_, ?_⟩
    · unfold Level.reps
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨(fun _ => true, fun _ => chg x (P.h i)), ?_, rfl⟩, ?_⟩
      · rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]; intro j; exact Finset.mem_univ _
        · rw [Fintype.mem_piFinset]
          intro j
          unfold Zset
          refine Finset.mem_insert_of_mem ?_
          rw [Finset.mem_biUnion]
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩,
            Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
      · have hv : Rep.val (⟨fun _ => true, fun _ => chg x (P.h i)⟩ : Rep m 1) = chg x (P.h i) := by
          simp [Rep.val, sg]
        rw [hv]
        simpa using hnorm
    · simp [Rep.val, sg]
  have hinj : Set.InjOn (fun x => chg x (P.h i)) (C i : Set (IVec m)) := by
    intro x hx x' hx' e
    have hxK := hC i hi hx
    have hxK' := hC i hi hx'
    simp only [K, Finset.mem_filter] at hxK hxK'
    exact chg_inj (sign_of_mem_signVecs hxK.1) (sign_of_mem_signVecs hxK'.1) (P.h_sign i) e
  have hcard : (C i).card ≤ (Ysums P S C 1).card := by
    refine Finset.card_le_card_of_injOn (fun x => chg x (P.h i)) ?_ hinj
    intro x hx
    exact hmem x hx
  have hne := card_Ysums_pos P S C 1
  have hune : (P.u : ℝ) ≠ 0 := hu'.ne'
  have hle : ((C i).card : ℝ) ≤ (Ysums P S C 1).card := by exact_mod_cast hcard
  have h1 := logc_le_of_card_le hle (Nat.one_le_cast.mpr (Finset.card_pos.mpr hne))
  unfold Hk
  have : (P.u : ℝ) * (Real.log (Ysums P S C 1).card / (((1 : ℕ) : ℝ) * P.u)) =
      Real.log (Ysums P S C 1).card := by
    push_cast
    field_simp
  rw [this]
  exact h1

end LocalCount.L4
