import LocalCount.Level.Entropy

/-!
# The coordinate chain rule with binary entropy (plan item E1)

For a random vector `Y ∈ β^n` and a set `S` of coordinates, the prefix `pref Y d S j` keeps the
coordinates `k ∈ S` with `k < j` and replaces the others by a constant `d`.  Then

* `chain_rule` : `∑_{j∈S} H(Y_j | prefix_j) ≤ H(Y)`;
* `condEnt_bool` : for a Boolean `B`, `H(B | Z) = 𝔼 h(ℙ(B = true | Z))`, `h` the binary entropy;
* `chain_binary` : `∑_{j∈S} 𝔼 h(q_j) ≤ H(Y)`, with `q_j = ℙ(R(Y_j) = true | prefix_j)`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-- Binary entropy `h(q) = -q log q - (1-q) log (1-q)`. -/
def hb (q : ℝ) : ℝ := Real.negMulLog q + Real.negMulLog (1 - q)

lemma hb_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ hb q :=
  add_nonneg (Real.negMulLog_nonneg h0 h1) (Real.negMulLog_nonneg (by linarith) (by linarith))

/-- `h(q) ≥ q log(1/ρ)` for `0 ≤ q ≤ ρ ≤ 1`, `ρ > 0`. -/
lemma hb_ge_log {q ρ : ℝ} (h0 : 0 ≤ q) (hqρ : q ≤ ρ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    q * Real.log (1 / ρ) ≤ hb q := by
  have h2 : 0 ≤ Real.negMulLog (1 - q) := Real.negMulLog_nonneg (by linarith) (by linarith)
  have h1 : q * Real.log (1 / ρ) ≤ Real.negMulLog q := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have hl := Real.log_le_log h hqρ
      have := mul_le_mul_of_nonneg_left hl h.le
      show q * Real.log (1 / ρ) ≤ -q * Real.log q
      rw [one_div, Real.log_inv]
      linarith
  unfold hb
  linarith

/-- The prefix of a random vector: keep the coordinates `k ∈ S` with `k < j`, others `d`. -/
def pref {Ω β : Type*} {n : ℕ} (Y : Ω → Fin n → β) (d : β) (S : Finset (Fin n)) (j : ℕ) :
    Ω → Fin n → β :=
  fun ω k => if k ∈ S ∧ (k : ℕ) < j then Y ω k else d

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {β γ : Type*}

lemma ent_const (c : β) : P.ent (fun _ : Ω => c) = 0 := by
  have h : ∀ ω : Ω, P.prob (fun _ : Ω => c) c = 1 := fun ω => by
    unfold prob
    simp [P.sum_one]
  unfold ent expect
  exact Finset.sum_eq_zero fun ω _ => by
    show P.p ω * -Real.log (P.prob (fun _ : Ω => c) c) = 0
    rw [h ω]
    simp

theorem ent_le_of_comp {f : Ω → β} {g : Ω → γ} (G : β → γ) (h : ∀ ω, g ω = G (f ω)) :
    P.ent g ≤ P.ent f :=
  P.ent_le_of_determined fun ω ω' hh => by rw [h ω, h ω', hh]

lemma ent_pref_succ {n : ℕ} (Y : Ω → Fin n → β) (d : β) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∈ S) :
    P.ent (jnt (fun ω => Y ω j) (pref Y d S j.val)) = P.ent (pref Y d S (j.val + 1)) := by
  apply le_antisymm
  · refine P.ent_le_of_comp (fun x : Fin n → β => (x j, fun k => if k ∈ S ∧ (k : ℕ) < j.val
      then x k else d)) fun ω => ?_
    refine Prod.ext ?_ ?_
    · show Y ω j = pref Y d S (j.val + 1) ω j
      have hj' : j ∈ S ∧ (j : ℕ) < j.val + 1 := ⟨hj, Nat.lt_succ_self _⟩
      simp only [pref, if_pos hj']
    · funext k
      show pref Y d S j.val ω k = _
      by_cases hk : k ∈ S ∧ (k : ℕ) < j.val
      · have hk' : k ∈ S ∧ (k : ℕ) < j.val + 1 := ⟨hk.1, by omega⟩
        simp only [pref, if_pos hk, if_pos hk']
      · simp only [pref, if_neg hk]
  · refine P.ent_le_of_comp (fun x : β × (Fin n → β) => fun k =>
      if k ∈ S ∧ (k : ℕ) < j.val + 1 then (if (k : ℕ) = j.val then x.1 else x.2 k) else d)
      fun ω => ?_
    funext k
    show pref Y d S (j.val + 1) ω k = _
    by_cases hk : k ∈ S ∧ (k : ℕ) < j.val + 1
    · by_cases hkj : (k : ℕ) = j.val
      · have e : k = j := Fin.ext hkj
        simp only [pref, jnt, if_pos hk, if_pos hkj]
        rw [e]
      · have hk' : k ∈ S ∧ (k : ℕ) < j.val := ⟨hk.1, by omega⟩
        simp only [pref, jnt, if_pos hk, if_neg hkj, if_pos hk']
    · simp only [pref, jnt, if_neg hk]

lemma pref_succ_of_not_mem {n : ℕ} (Y : Ω → Fin n → β) (d : β) (S : Finset (Fin n)) (j : Fin n)
    (hj : j ∉ S) : pref Y d S (j.val + 1) = pref Y d S j.val := by
  funext ω k
  have : (k ∈ S ∧ (k : ℕ) < j.val + 1) ↔ (k ∈ S ∧ (k : ℕ) < j.val) := by
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hne : (k : ℕ) ≠ j.val := fun e => hj (by rwa [Fin.ext e] at h1)
      omega
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by omega⟩
  simp only [pref, this]

/-- **Chain rule over coordinates.** `∑_{j ∈ S} H(Y_j | prefix_j) ≤ H(Y)`. -/
theorem chain_rule {n : ℕ} (Y : Ω → Fin n → β) (d : β) (S : Finset (Fin n)) :
    ∑ j ∈ S, P.condEnt (fun ω => Y ω j) (pref Y d S j.val) ≤ P.ent Y := by
  have hstep : ∀ j ∈ S, P.condEnt (fun ω => Y ω j) (pref Y d S j.val) =
      P.ent (pref Y d S (j.val + 1)) - P.ent (pref Y d S j.val) := by
    intro j hj
    unfold condEnt
    rw [P.ent_pref_succ Y d S j hj]
  have hsub : ∑ j ∈ S, (P.ent (pref Y d S (j.val + 1)) - P.ent (pref Y d S j.val)) =
      ∑ j : Fin n, (P.ent (pref Y d S (j.val + 1)) - P.ent (pref Y d S j.val)) := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro j _ hj
    rw [P.pref_succ_of_not_mem Y d S j hj, sub_self]
  have htel : ∑ j : Fin n, (P.ent (pref Y d S (j.val + 1)) - P.ent (pref Y d S j.val)) =
      P.ent (pref Y d S n) - P.ent (pref Y d S 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => P.ent (pref Y d S (i + 1)) - P.ent (pref Y d S i)) n]
    exact Finset.sum_range_sub (fun i => P.ent (pref Y d S i)) n
  have h0 : P.ent (pref Y d S 0) = 0 := by
    have : pref Y d S 0 = fun _ : Ω => (fun _ : Fin n => d) := by
      funext ω k
      simp [pref]
    rw [this]
    exact P.ent_const _
  have hn : P.ent (pref Y d S n) ≤ P.ent Y :=
    P.ent_le_of_comp (fun x : Fin n → β => fun k => if k ∈ S ∧ (k : ℕ) < n then x k else d)
      fun ω => rfl
  rw [Finset.sum_congr rfl hstep, hsub, htel, h0]
  linarith

lemma sum_prob_bool (Z : Ω → γ) (B : Ω → Bool) (z : γ) :
    P.prob (jnt Z B) (z, true) + P.prob (jnt Z B) (z, false) = P.prob Z z := by
  have := P.sum_prob_jnt Z B (Finset.univ : Finset Bool) (fun _ => Finset.mem_univ _) z
  rw [Fintype.sum_bool] at this
  exact this

lemma ent_eq_sum_negMulLog (f : Ω → β) (A : Finset β) (hA : ∀ ω, f ω ∈ A) :
    P.ent f = ∑ x ∈ A, Real.negMulLog (P.prob f x) := by
  unfold ent
  refine (P.expect_comp f (fun x => -Real.log (P.prob f x)) A hA).trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Real.negMulLog]
  ring

/-- **Conditional entropy of a Boolean**: `H(B | Z) = 𝔼 h(ℙ(B = true | Z))`, in the form
`H(Z, B) - H(Z)`. -/
theorem condEnt_bool (B : Ω → Bool) (Z : Ω → γ) :
    P.ent (jnt Z B) - P.ent Z =
      P.expect (fun ω => hb (P.prob (jnt Z B) (Z ω, true) / P.prob Z (Z ω))) := by
  let A : Finset γ := Finset.univ.image Z
  have hA : ∀ ω, Z ω ∈ A := fun ω => Finset.mem_image_of_mem Z (Finset.mem_univ ω)
  have hAB : ∀ ω, jnt Z B ω ∈ A ×ˢ (Finset.univ : Finset Bool) := fun ω =>
    Finset.mem_product.mpr ⟨hA ω, Finset.mem_univ _⟩
  rw [P.ent_eq_sum_negMulLog (jnt Z B) _ hAB, P.ent_eq_sum_negMulLog Z A hA, Finset.sum_product]
  have hE := P.expect_comp Z (fun z => hb (P.prob (jnt Z B) (z, true) / P.prob Z z)) A hA
  refine Eq.trans ?_ hE.symm
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_bool]
  have hsum := P.sum_prob_bool Z B z
  have hut : 0 ≤ P.prob (jnt Z B) (z, true) := P.prob_nonneg _ _
  have huf : 0 ≤ P.prob (jnt Z B) (z, false) := P.prob_nonneg _ _
  by_cases hv : P.prob Z z = 0
  · have h1 : P.prob (jnt Z B) (z, true) = 0 := by linarith
    have h2 : P.prob (jnt Z B) (z, false) = 0 := by linarith
    rw [h1, h2, hv]
    simp
  · obtain ⟨q, hq⟩ : ∃ q : ℝ, q = P.prob (jnt Z B) (z, true) / P.prob Z z := ⟨_, rfl⟩
    have e1 : P.prob (jnt Z B) (z, true) = P.prob Z z * q := by
      rw [hq]; field_simp
    have e2 : P.prob (jnt Z B) (z, false) = P.prob Z z * (1 - q) := by
      rw [mul_sub, mul_one, ← e1]; linarith
    rw [← hq, e1, e2, Real.negMulLog_mul, Real.negMulLog_mul]
    unfold hb
    ring

/-- **Chain rule with binary entropy.** For `R : β → Bool` (for integers, `R x = (x ≠ 0)`), with
`q_j = ℙ(R(Y_j) = true | prefix_j)`,
`∑_{j ∈ S} 𝔼 h(q_j) ≤ H(Y)`. -/
theorem chain_binary {n : ℕ} (Y : Ω → Fin n → β) (d : β) (S : Finset (Fin n)) (R : β → Bool) :
    ∑ j ∈ S, P.expect (fun ω => hb
        (P.prob (jnt (pref Y d S j.val) (fun ω => R (Y ω j))) (pref Y d S j.val ω, true) /
          P.prob (pref Y d S j.val) (pref Y d S j.val ω))) ≤ P.ent Y := by
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (P.chain_rule Y d S)
  rw [← P.condEnt_bool (fun ω => R (Y ω j)) (pref Y d S j.val)]
  have h1 := P.condEnt_le_of_determined (Y := fun ω => R (Y ω j)) (M := fun ω => Y ω j)
    (t := pref Y d S j.val) (fun ω ω' h _ => congrArg R h)
  unfold condEnt at h1 ⊢
  rw [P.ent_jnt_comm (pref Y d S j.val) (fun ω => R (Y ω j))]
  exact h1

end FinProb

end Entropy
end LocalCount.Level
