import LocalCount.Level.EntropyChain

/-!
# Entropy toolkit, gaps (plan item E1)

* `ent_of_injective`, `ent_uniform_of_injective` : entropy of an injective function of a uniform law;
* `condEnt_of_fibre` : if `(f, T)` is injective and `p ω * N (T ω) = ℙ(T = T ω)` (uniform on the
  fibres of `T`), then `H(f | T) = 𝔼 log N(T)`;
* `condEnt_pi_le`, `condEnt_le_sum_of_determined` : decoding from `r` messages;
* `unif`, `chain_uniform` : the chain rule with binary entropy for a uniform law on a finite set
  of integer vectors, in counting form (`qcond`).
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy
namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {β γ : Type*}

lemma prob_of_injective {f : Ω → β} (hf : Function.Injective f) (ω : Ω) :
    P.prob f (f ω) = P.p ω := by
  unfold prob
  rw [Finset.sum_eq_single ω]
  · simp
  · intro ω' _ hne
    have : f ω' ≠ f ω := fun h => hne (hf h)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ ω) h

theorem ent_of_injective {f : Ω → β} (hf : Function.Injective f) :
    P.ent f = P.expect fun ω => -Real.log (P.p ω) := by
  unfold ent
  simp only [P.prob_of_injective hf]

/-- **Entropy of an injective function of a uniform law** is the logarithm of the cardinality. -/
theorem ent_uniform_of_injective {n : ℕ} (hn : 0 < n) (hcard : Fintype.card Ω = n)
    (hp : ∀ ω, P.p ω = 1 / (n : ℝ)) {f : Ω → β} (hf : Function.Injective f) :
    P.ent f = Real.log n := by
  rw [P.ent_of_injective hf]
  unfold expect
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [hp, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, one_div, Real.log_inv,
    neg_neg]
  field_simp

/-- **Conditional entropy on a fibre-uniform space.** If `(f, T)` determines `ω` and the weight of
`ω` is `ℙ(T = T ω) / N(T ω)`, then `H(f | T) = 𝔼 log N(T)`. -/
theorem condEnt_of_fibre {f : Ω → β} {T : Ω → γ}
    (hinj : ∀ ω ω', f ω = f ω' → T ω = T ω' → ω = ω') (N : γ → ℕ)
    (hN : ∀ ω, P.p ω * N (T ω) = P.prob T (T ω)) :
    P.condEnt f T = P.expect fun ω => Real.log (N (T ω)) := by
  have hj : ∀ ω, P.prob (jnt f T) (jnt f T ω) = P.p ω := by
    intro ω
    unfold prob
    rw [Finset.sum_eq_single ω]
    · simp
    · intro ω' _ hne
      have : jnt f T ω' ≠ jnt f T ω := by
        intro h
        exact hne (hinj ω' ω (congrArg Prod.fst h) (congrArg Prod.snd h))
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ ω) h
  unfold condEnt ent expect
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  show P.p ω * -Real.log (P.prob (jnt f T) (jnt f T ω)) - P.p ω * -Real.log (P.prob T (T ω)) =
    P.p ω * Real.log (N (T ω))
  rw [hj ω]
  rcases (P.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]
    simp
  · have hpt := P.prob_pos T ω h0
    have hN' := hN ω
    have hNpos : (0 : ℝ) < N (T ω) := by
      by_contra hle
      push_neg at hle
      have h00 : (N (T ω) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h00, mul_zero] at hN'
      linarith
    rw [← hN', Real.log_mul h0.ne' hNpos.ne']
    ring

/-- Conditional subadditivity for `r` messages. -/
theorem condEnt_pi_le {δ γ' : Type*} (t : Ω → γ') :
    ∀ (r : ℕ) (M : Fin r → Ω → δ),
      P.condEnt (fun ω j => M j ω) t ≤ ∑ j, P.condEnt (M j) t := by
  intro r
  induction r with
  | zero =>
    intro M
    have h : P.ent (jnt (fun ω (j : Fin 0) => M j ω) t) ≤ P.ent t := by
      refine P.ent_le_of_determined fun ω ω' hh => ?_
      exact Prod.ext (funext fun j => j.elim0) hh
    unfold condEnt
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    linarith
  | succ r ih =>
    intro M
    have h1 : P.condEnt (fun ω j => M j ω) t ≤
        P.condEnt (jnt (M 0) (fun ω (j : Fin r) => M j.succ ω)) t := by
      refine P.condEnt_le_of_determined fun ω ω' hM _ => ?_
      have h0 : M 0 ω' = M 0 ω := congrArg Prod.fst hM
      have hs : (fun j : Fin r => M j.succ ω') = fun j => M j.succ ω := congrArg Prod.snd hM
      show (fun j => M j ω') = fun j => M j ω
      funext j
      induction j using Fin.cases with
      | zero => exact h0
      | succ j => exact congrFun hs j
    have h2 := P.condEnt_jnt_le (M 0) (fun ω (j : Fin r) => M j.succ ω) t
    have h3 : P.condEnt (fun ω (j : Fin r) => M j.succ ω) t ≤ ∑ j : Fin r, P.condEnt (M j.succ) t :=
      ih (fun j => M j.succ)
    rw [Fin.sum_univ_succ]
    linarith

/-- **Decoding inequality (`r` messages).** If `Y` is determined by `(t, M₁, …, M_r)`, then
`H(Y | t) ≤ ∑ H(M_j | t)`. -/
theorem condEnt_le_sum_of_determined {δ γ' : Type*} {Y : Ω → β} {t : Ω → γ'} {r : ℕ}
    {M : Fin r → Ω → δ}
    (h : ∀ ω ω', (∀ j, M j ω' = M j ω) → t ω' = t ω → Y ω' = Y ω) :
    P.condEnt Y t ≤ ∑ j, P.condEnt (M j) t :=
  le_trans (P.condEnt_le_of_determined (M := fun ω j => M j ω)
    (fun ω ω' hM ht => h ω ω' (fun j => congrFun hM j) ht)) (P.condEnt_pi_le t r M)

end FinProb

/-! ## The uniform law on a finite set -/

/-- The uniform law on the elements of a nonempty finset. -/
def unif {α : Type*} (F : Finset α) (hF : F.Nonempty) : FinProb ↥F where
  p _ := 1 / (F.card : ℝ)
  nonneg _ := by positivity
  sum_one := by
    have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    field_simp

lemma unif_p {α : Type*} (F : Finset α) (hF : F.Nonempty) (ω : ↥F) :
    (unif F hF).p ω = 1 / (F.card : ℝ) := rfl

lemma unif_prob {α β : Type*} (F : Finset α) (hF : F.Nonempty) (φ : α → β) (b : β) :
    (unif F hF).prob (fun ω : ↥F => φ ω.1) b =
      (∑ y ∈ F, if φ y = b then (1 : ℝ) else 0) / F.card := by
  unfold FinProb.prob
  simp only [unif_p]
  have e : ∀ ω : ↥F, (if φ ω.1 = b then 1 / (F.card : ℝ) else 0) =
      (fun y => if φ y = b then 1 / (F.card : ℝ) else 0) ω.1 := fun _ => rfl
  rw [Finset.sum_congr rfl (fun ω _ => e ω),
    Finset.sum_coe_sort F (fun y => if φ y = b then 1 / (F.card : ℝ) else 0), Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

lemma expect_unif {α : Type*} (F : Finset α) (hF : F.Nonempty) (g : α → ℝ) :
    (unif F hF).expect (fun ω : ↥F => g ω.1) = (∑ y ∈ F, g y) / F.card := by
  unfold FinProb.expect
  simp only [unif_p]
  rw [Finset.sum_coe_sort F (fun y => 1 / (F.card : ℝ) * g y), ← Finset.mul_sum]
  ring

/-! ## The chain rule for a uniform vector, in counting form -/

/-- The prefix of `y`: coordinates `k ∈ S`, `k < j`, kept, the others set to `0`. -/
def prefv {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (y : Fin n → ℤ) : Fin n → ℤ :=
  fun k => if k ∈ S ∧ (k : ℕ) < j.val then y k else 0

lemma prefv_eq_iff {n : ℕ} (S : Finset (Fin n)) (j : Fin n) (y y' : Fin n → ℤ) :
    prefv S j y' = prefv S j y ↔ ∀ k ∈ S, (k : ℕ) < j.val → y' k = y k := by
  constructor
  · intro h k hk hkj
    have := congrFun h k
    simpa [prefv, hk, hkj] using this
  · intro h
    funext k
    by_cases hk : k ∈ S ∧ (k : ℕ) < j.val
    · simp only [prefv, if_pos hk]
      exact h k hk.1 hk.2
    · simp only [prefv, if_neg hk]

/-- `q_j(y)`: the fraction of `F` agreeing with `y` on the earlier coordinates of `S` that is
nonzero at `j`. -/
def qcond {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n) (y : Fin n → ℤ) : ℝ :=
  (∑ y' ∈ F, if ((∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) ∧ y' j ≠ 0) then (1 : ℝ) else 0) /
    (∑ y' ∈ F, if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y k) then (1 : ℝ) else 0)

lemma chain_arg_eq {n : ℕ} (F : Finset (Fin n → ℤ)) (hF : F.Nonempty) (S : Finset (Fin n))
    (j : Fin n) (y : ↥F) :
    (unif F hF).prob (jnt (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val)
        (fun ω : ↥F => decide (ω.1 j ≠ 0))) (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val y, true) /
      (unif F hF).prob (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val)
        (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val y) = qcond F S j y.1 := by
  have hnum : (unif F hF).prob (jnt (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val)
        (fun ω : ↥F => decide (ω.1 j ≠ 0))) (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val y, true)
      = (∑ y' ∈ F, if ((∀ k ∈ S, (k : ℕ) < j.val → y' k = y.1 k) ∧ y' j ≠ 0) then (1 : ℝ) else 0)
          / F.card := by
    refine (unif_prob F hF (fun y' => (prefv S j y', decide (y' j ≠ 0)))
      (prefv S j y.1, true)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [Prod.mk.injEq, prefv_eq_iff, decide_eq_true_iff]
  have hden : (unif F hF).prob (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val)
        (pref (fun ω : ↥F => ω.1) (0 : ℤ) S j.val y)
      = (∑ y' ∈ F, if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y.1 k) then (1 : ℝ) else 0)
          / F.card := by
    refine (unif_prob F hF (fun y' => prefv S j y') (prefv S j y.1)).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp only [prefv_eq_iff]
  rw [hnum, hden]
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have hb' : (0 : ℝ) < ∑ y' ∈ F, if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y.1 k) then (1 : ℝ) else 0 := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun y' => if (∀ k ∈ S, (k : ℕ) < j.val → y' k = y.1 k) then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) y.2)
    simp
  have hB := hb'.ne'
  unfold qcond
  field_simp

/-- **The chain rule for a uniform vector on a finite set (counting form).** For a nonempty finite
set `F` of integer vectors and a set `S` of coordinates,
`∑_{j ∈ S} 𝔼_Y h(q_j(Y)) ≤ log |F|`, where `q_j(Y)` is the fraction of members of `F` that agree with
`Y` on the earlier coordinates of `S` and are nonzero at `j`. -/
theorem chain_uniform {n : ℕ} (F : Finset (Fin n → ℤ)) (hF : F.Nonempty) (S : Finset (Fin n)) :
    ∑ j ∈ S, (∑ y ∈ F, hb (qcond F S j y)) / F.card ≤ Real.log F.card := by
  have hc := (unif F hF).chain_binary (fun ω : ↥F => ω.1) (0 : ℤ) S (fun x : ℤ => decide (x ≠ 0))
  have hent := (unif F hF).ent_le_log (fun ω : ↥F => ω.1) F (fun ω => ω.2) hF
  refine le_trans (le_of_eq ?_) (le_trans hc hent)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← expect_unif F hF (fun y => hb (qcond F S j y))]
  exact congrArg (unif F hF).expect
    (funext fun ω => congrArg hb (chain_arg_eq F hF S j ω).symm)

end Entropy
end LocalCount.Level
