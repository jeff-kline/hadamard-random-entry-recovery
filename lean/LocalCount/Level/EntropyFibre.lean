import LocalCount.Level.EntropyUniform

/-!
# Entropy toolkit, fibre counting and prefix chains (plan item E3a)

* `condEnt_cond_le` : conditioning reduces entropy, `H(f | t, g) ≤ H(f | t)`;
* `condEnt_le_log_fibre` : `H(f | g) ≤ 𝔼 log |B(g)|` if `f ω ∈ B (g ω)`;
* `pre t M k` : the prefix `(t, M_0, …, M_{k-1})` (later messages blanked);
* `ent_pre_le` : chain inequality `H(t, M_<r) ≤ H(t) + ∑_{j<r} H(M_j | t, M_<j)`;
* `condEnt_le_sum_prefix` : if `Y` is determined by `(t, M_<r)`, `H(Y | t) ≤ ∑_j H(M_j | t, M_<j)`;
* `condEnt_le_sum_log` : the same, with each term bounded by the log of a fibre count `B j (pre j)`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-- The prefix `(t, M_0, …, M_{k-1})`: messages with index `≥ k` are blanked to `none`. -/
def pre {Ω γ δ : Type*} (t : Ω → γ) (M : ℕ → Ω → δ) (k : ℕ) (ω : Ω) : γ × (ℕ → Option δ) :=
  (t ω, fun j => if j < k then some (M j ω) else none)

lemma pre_eq_iff {Ω γ δ : Type*} (t : Ω → γ) (M : ℕ → Ω → δ) (k : ℕ) (ω ω' : Ω) :
    pre t M k ω' = pre t M k ω ↔ t ω' = t ω ∧ ∀ j, j < k → M j ω' = M j ω := by
  constructor
  · intro h
    simp only [pre, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨h1, fun j hj => ?_⟩
    have := congrFun h2 j
    simpa [hj] using this
  · rintro ⟨h1, h2⟩
    simp only [pre, Prod.mk.injEq]
    refine ⟨h1, funext fun j => ?_⟩
    by_cases hj : j < k
    · simp [hj, h2 j hj]
    · simp [hj]

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {β γ δ : Type*}

lemma ent_jnt_assoc (f : Ω → β) (t : Ω → γ) (g : Ω → δ) :
    P.ent (jnt f (jnt t g)) = P.ent (jnt t (jnt f g)) := by
  apply le_antisymm
  · refine P.ent_le_of_determined fun ω ω' h => ?_
    simp only [jnt, Prod.mk.injEq] at h ⊢
    tauto
  · refine P.ent_le_of_determined fun ω ω' h => ?_
    simp only [jnt, Prod.mk.injEq] at h ⊢
    tauto

/-- **Conditioning reduces entropy.** `H(f | t, g) ≤ H(f | t)`. -/
theorem condEnt_cond_le (f : Ω → β) (t : Ω → γ) (g : Ω → δ) :
    P.condEnt f (jnt t g) ≤ P.condEnt f t := by
  unfold condEnt
  have h := P.ent_jnt_add_le t f g
  rw [P.ent_jnt_assoc f t g, P.ent_jnt_comm f t]
  linarith

/-- **Conditional counting bound.** If `f ω ∈ B (g ω)` for all `ω`, then
`H(f | g) ≤ 𝔼 log |B (g)|`. -/
theorem condEnt_le_log_fibre (f : Ω → β) (g : Ω → γ) (B : γ → Finset β)
    (hB : ∀ ω, f ω ∈ B (g ω)) :
    P.condEnt f g ≤ P.expect fun ω => Real.log ((B (g ω)).card : ℝ) := by
  let Cs : Finset γ := Finset.univ.image g
  let Bs : Finset β := Finset.univ.image f
  have hCs : ∀ ω, g ω ∈ Cs := fun ω => Finset.mem_image_of_mem g (Finset.mem_univ ω)
  have hBs : ∀ ω, f ω ∈ Bs := fun ω => Finset.mem_image_of_mem f (Finset.mem_univ ω)
  let q : γ × β → ℝ := fun x =>
    if x.2 ∈ B x.1 then P.prob g x.1 / ((B x.1).card : ℝ) else 0
  have hq0 : ∀ x, 0 ≤ q x := by
    intro x
    by_cases h : x.2 ∈ B x.1
    · have h' : q x = P.prob g x.1 / ((B x.1).card : ℝ) := if_pos h
      rw [h']
      exact div_nonneg (P.prob_nonneg _ _) (Nat.cast_nonneg _)
    · have h' : q x = 0 := if_neg h
      exact le_of_eq h'.symm
  have hq1 : ∑ x ∈ Cs ×ˢ Bs, q x ≤ 1 := by
    rw [Finset.sum_product]
    have hc : ∀ c ∈ Cs, ∑ b ∈ Bs, q (c, b) ≤ P.prob g c := by
      intro c _
      have e : ∑ b ∈ Bs, q (c, b) =
          ∑ b ∈ Bs.filter (fun b => b ∈ B c), P.prob g c / ((B c).card : ℝ) := by
        rw [Finset.sum_filter]
        try rfl
      rw [e, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Bs.filter (fun b => b ∈ B c)).card : ℝ) ≤ ((B c).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun b hb => (Finset.mem_filter.mp hb).2)
      rcases (Nat.cast_nonneg (B c).card : (0 : ℝ) ≤ ((B c).card : ℝ)).eq_or_lt with h0 | h0
      · rw [← h0, div_zero, mul_zero]
        exact P.prob_nonneg g c
      · have hN : ((B c).card : ℝ) ≠ 0 := h0.ne'
        calc ((Bs.filter (fun b => b ∈ B c)).card : ℝ) * (P.prob g c / ((B c).card : ℝ))
            ≤ ((B c).card : ℝ) * (P.prob g c / ((B c).card : ℝ)) :=
              mul_le_mul_of_nonneg_right hcard (div_nonneg (P.prob_nonneg g c) h0.le)
          _ = P.prob g c := by field_simp
    exact (Finset.sum_le_sum hc).trans (le_of_eq (P.sum_prob g Cs hCs))
  have hpos : ∀ ω, 0 < P.p ω → 0 < q (jnt g f ω) := by
    intro ω hω
    have h3 : q (jnt g f ω) = P.prob g (g ω) / ((B (g ω)).card : ℝ) := if_pos (hB ω)
    have h2 : (0 : ℝ) < ((B (g ω)).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨f ω, hB ω⟩
    rw [h3]
    exact div_pos (P.prob_pos g ω hω) h2
  have h := P.gibbs (jnt g f) q (Cs ×ˢ Bs)
    (fun ω => Finset.mem_product.mpr ⟨hCs ω, hBs ω⟩) hq0 hq1 hpos
  have e : P.expect (fun ω => -Real.log (q (jnt g f ω))) =
      P.ent g + P.expect (fun ω => Real.log ((B (g ω)).card : ℝ)) := by
    unfold ent expect
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 := P.prob_pos g ω h0
      have h2 : (0 : ℝ) < ((B (g ω)).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨f ω, hB ω⟩
      have h3 : q (jnt g f ω) = P.prob g (g ω) / ((B (g ω)).card : ℝ) := if_pos (hB ω)
      show P.p ω * -Real.log (q (jnt g f ω)) =
        P.p ω * -Real.log (P.prob g (g ω)) + P.p ω * Real.log ((B (g ω)).card : ℝ)
      rw [h3, Real.log_div h1.ne' h2.ne']
      ring
  rw [e] at h
  unfold condEnt
  rw [P.ent_jnt_comm f g]
  linarith

/-- **Chain inequality.** `H(t, M_<r) ≤ H(t) + ∑_{j<r} H(M_j | t, M_<j)`. -/
theorem ent_pre_le (t : Ω → γ) (M : ℕ → Ω → δ) :
    ∀ r : ℕ, P.ent (pre t M r) ≤ P.ent t + ∑ j ∈ Finset.range r, P.condEnt (M j) (pre t M j) := by
  intro r
  induction r with
  | zero =>
    have h0 : P.ent (pre t M 0) ≤ P.ent t := by
      refine P.ent_le_of_determined fun ω ω' h => ?_
      rw [pre_eq_iff]
      exact ⟨h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    rw [Finset.sum_range_zero, add_zero]
    exact h0
  | succ r ih =>
    have h1 : P.ent (pre t M (r + 1)) ≤ P.ent (jnt (M r) (pre t M r)) := by
      refine P.ent_le_of_determined fun ω ω' h => ?_
      simp only [jnt, Prod.mk.injEq] at h
      obtain ⟨hM, hp⟩ := h
      rw [pre_eq_iff] at hp ⊢
      refine ⟨hp.1, fun j hj => ?_⟩
      by_cases hlt : j < r
      · exact hp.2 j hlt
      · have hjr : j = r := by omega
        rw [hjr]
        exact hM
    have h2 : P.ent (jnt (M r) (pre t M r)) = P.condEnt (M r) (pre t M r) + P.ent (pre t M r) := by
      unfold condEnt
      ring
    rw [Finset.sum_range_succ]
    linarith

/-- **Decoding from a prefix chain.** If `Y` is determined by `(t, M_0, …, M_{r-1})`, then
`H(Y | t) ≤ ∑_{j<r} H(M_j | t, M_<j)`. -/
theorem condEnt_le_sum_prefix (t : Ω → γ) (M : ℕ → Ω → δ) (r : ℕ) {Y : Ω → β}
    (h : ∀ ω ω', (∀ j, j < r → M j ω' = M j ω) → t ω' = t ω → Y ω' = Y ω) :
    P.condEnt Y t ≤ ∑ j ∈ Finset.range r, P.condEnt (M j) (pre t M j) := by
  have h1 : P.ent (jnt Y t) ≤ P.ent (pre t M r) := by
    refine P.ent_le_of_determined fun ω ω' hp => ?_
    rw [pre_eq_iff] at hp
    have hy := h ω ω' hp.2 hp.1
    simp only [jnt, Prod.mk.injEq]
    exact ⟨hy, hp.1⟩
  have h2 := P.ent_pre_le t M r
  have h3 : P.condEnt Y t = P.ent (jnt Y t) - P.ent t := rfl
  rw [h3]
  linarith

/-- **Decoding with fibre counts.** If `Y` is determined by `(t, M_0, …, M_{r-1})` and
`M_j ∈ B j (t, M_<j)`, then `H(Y | t) ≤ ∑_j 𝔼 log |B j (t, M_<j)|`. -/
theorem condEnt_le_sum_log (t : Ω → γ) (M : ℕ → Ω → δ) (r : ℕ) {Y : Ω → β}
    (B : ℕ → γ × (ℕ → Option δ) → Finset δ)
    (hB : ∀ j ω, M j ω ∈ B j (pre t M j ω))
    (h : ∀ ω ω', (∀ j, j < r → M j ω' = M j ω) → t ω' = t ω → Y ω' = Y ω) :
    P.condEnt Y t ≤
      ∑ j ∈ Finset.range r, P.expect fun ω => Real.log ((B j (pre t M j ω)).card : ℝ) :=
  (P.condEnt_le_sum_prefix t M r h).trans
    (Finset.sum_le_sum fun j _ => P.condEnt_le_log_fibre (M j) (pre t M j) (B j) (hB j))

end FinProb

end Entropy
end LocalCount.Level
