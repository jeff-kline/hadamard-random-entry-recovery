import Mathlib

/-!
# A finite entropy toolkit (plan item E1)

A finite probability space `Ω` with weights `P.p`.  For `f : Ω → β` the law is `P.prob f b = ℙ(f = b)`
and the entropy is the expected surprisal `H(f) = 𝔼 [-log ℙ(f = f(ω))]`, which agrees with
`-∑_b ℙ(f=b) log ℙ(f=b)`.  Everything is derived from the Gibbs inequality `gibbs`.

Main results (all for arbitrary finite `Ω` and arbitrary types `β γ`):
* `ent_nonneg`, `ent_le_log` : `0 ≤ H(f) ≤ log |B|` for any finset `B` containing the range.
* `ent_le_of_determined` : data processing, `H(g) ≤ H(f)` if `g` is determined by `f`.
* `ent_jnt_le` : subadditivity `H(f,g) ≤ H(f) + H(g)`.
* `ent_jnt_add_le` : strong subadditivity `H(t,f,g) + H(t) ≤ H(t,f) + H(t,g)`.
* `condEnt_jnt_le` : conditional subadditivity.
* `condEnt_le_of_determined` : the decoding inequality for one message.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω, p ω = 1

/-- The pair of two functions. -/
def jnt {Ω β γ : Type*} (f : Ω → β) (g : Ω → γ) : Ω → β × γ := fun ω => (f ω, g ω)

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {β γ : Type*}

/-- `ℙ(f = b)`. -/
def prob (f : Ω → β) (b : β) : ℝ := ∑ ω, if f ω = b then P.p ω else 0

/-- Expectation. -/
def expect (g : Ω → ℝ) : ℝ := ∑ ω, P.p ω * g ω

/-- Shannon entropy (natural logarithm) as expected surprisal. -/
def ent (f : Ω → β) : ℝ := P.expect fun ω => -Real.log (P.prob f (f ω))

/-- Conditional entropy `H(f | g) = H(f, g) - H(g)`. -/
def condEnt (f : Ω → β) (g : Ω → γ) : ℝ := P.ent (jnt f g) - P.ent g

lemma prob_nonneg (f : Ω → β) (b : β) : 0 ≤ P.prob f b :=
  Finset.sum_nonneg fun ω _ => by
    split_ifs with h
    exacts [P.nonneg ω, le_rfl]

lemma prob_le_one (f : Ω → β) (b : β) : P.prob f b ≤ 1 := by
  calc P.prob f b ≤ ∑ ω, P.p ω := Finset.sum_le_sum fun ω _ => by
        split_ifs with h
        exacts [le_rfl, P.nonneg ω]
    _ = 1 := P.sum_one

lemma le_prob (f : Ω → β) (ω : Ω) : P.p ω ≤ P.prob f (f ω) := by
  unfold prob
  calc P.p ω = (fun ω' => if f ω' = f ω then P.p ω' else 0) ω := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun ω' => if f ω' = f ω then P.p ω' else 0)
        (fun ω' _ => by
          split_ifs with h
          exacts [P.nonneg ω', le_rfl]) (Finset.mem_univ ω)

lemma prob_pos (f : Ω → β) (ω : Ω) (h : 0 < P.p ω) : 0 < P.prob f (f ω) :=
  lt_of_lt_of_le h (P.le_prob f ω)

/-- Monotonicity of the law along determination. -/
lemma prob_mono {f : Ω → β} {g : Ω → γ} (ω : Ω) (h : ∀ ω', f ω' = f ω → g ω' = g ω) :
    P.prob f (f ω) ≤ P.prob g (g ω) := by
  unfold prob
  apply Finset.sum_le_sum
  intro ω' _
  by_cases h1 : f ω' = f ω
  · rw [if_pos h1, if_pos (h ω' h1)]
  · rw [if_neg h1]
    split_ifs with h2
    exacts [P.nonneg ω', le_rfl]

lemma sum_prob (f : Ω → β) (B : Finset β) (hB : ∀ ω, f ω ∈ B) : ∑ b ∈ B, P.prob f b = 1 := by
  unfold prob
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun ω _ => ?_) P.sum_one
  rw [Finset.sum_ite_eq, if_pos (hB ω)]

/-- Marginalisation of the second coordinate of a pair. -/
lemma sum_prob_jnt (t : Ω → γ) (f : Ω → β) (A : Finset β) (hA : ∀ ω, f ω ∈ A) (c : γ) :
    ∑ a ∈ A, P.prob (jnt t f) (c, a) = P.prob t c := by
  unfold prob
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  have e : ∀ a, (if jnt t f ω = (c, a) then P.p ω else 0) =
      if t ω = c then (if f ω = a then P.p ω else 0) else 0 := by
    intro a
    unfold jnt
    by_cases h1 : t ω = c <;> by_cases h2 : f ω = a <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun a _ => e a)]
  by_cases h : t ω = c
  · rw [if_pos h]
    calc ∑ a ∈ A, (if t ω = c then (if f ω = a then P.p ω else 0) else 0)
        = ∑ a ∈ A, (if f ω = a then P.p ω else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [if_pos h]
      _ = P.p ω := by rw [Finset.sum_ite_eq, if_pos (hA ω)]
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun a _ => by rw [if_neg h]

lemma expect_const (c : ℝ) : P.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, P.sum_one, one_mul]

/-- Change of variables for the expectation of a function of `f`. -/
lemma expect_comp (f : Ω → β) (g : β → ℝ) (B : Finset β) (hB : ∀ ω, f ω ∈ B) :
    P.expect (fun ω => g (f ω)) = ∑ b ∈ B, P.prob f b * g b := by
  unfold expect prob
  calc ∑ ω, P.p ω * g (f ω)
      = ∑ ω, ∑ b ∈ B, (if f ω = b then P.p ω else 0) * g b := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        have : ∀ b ∈ B, (if f ω = b then P.p ω else 0) * g b =
            if f ω = b then P.p ω * g b else 0 := by
          intro b _
          split_ifs <;> simp
        rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos (hB ω)]
    _ = ∑ b ∈ B, ∑ ω, (if f ω = b then P.p ω else 0) * g b := Finset.sum_comm
    _ = ∑ b ∈ B, (∑ ω, if f ω = b then P.p ω else 0) * g b :=
        Finset.sum_congr rfl fun b _ => by rw [Finset.sum_mul]

/-- **Gibbs inequality.** For a sub-probability weight `q` on a finset `B` containing the range of
`f`, positive wherever `f` takes a value with positive probability,
`H(f) ≤ 𝔼 [-log q(f)]`. -/
theorem gibbs (f : Ω → β) (q : β → ℝ) (B : Finset β) (hB : ∀ ω, f ω ∈ B)
    (hq0 : ∀ b, 0 ≤ q b) (hq1 : ∑ b ∈ B, q b ≤ 1) (hpos : ∀ ω, 0 < P.p ω → 0 < q (f ω)) :
    P.ent f ≤ P.expect fun ω => -Real.log (q (f ω)) := by
  have key : ∀ ω, P.p ω * (Real.log (q (f ω)) - Real.log (P.prob f (f ω))) ≤
      P.p ω * (q (f ω) / P.prob f (f ω) - 1) := by
    intro ω
    rcases (P.nonneg ω).eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 := hpos ω h
      have h2 := P.prob_pos f ω h
      have h3 := Real.log_le_sub_one_of_pos (div_pos h1 h2)
      rw [Real.log_div h1.ne' h2.ne'] at h3
      exact mul_le_mul_of_nonneg_left h3 h.le
  have hsum : ∑ ω, P.p ω * (q (f ω) / P.prob f (f ω)) ≤ 1 := by
    have h := P.expect_comp f (fun b => q b / P.prob f b) B hB
    refine le_trans (le_of_eq h) ?_
    calc ∑ b ∈ B, P.prob f b * (q b / P.prob f b) ≤ ∑ b ∈ B, q b := by
          apply Finset.sum_le_sum
          intro b _
          rcases (P.prob_nonneg f b).eq_or_lt with h0 | h0
          · rw [← h0]; simp [hq0 b]
          · have hne := h0.ne'
            exact le_of_eq (by field_simp)
      _ ≤ 1 := hq1
  have h1 := Finset.sum_le_sum (fun ω (_ : ω ∈ Finset.univ) => key ω)
  have h2 : ∑ ω, P.p ω * (q (f ω) / P.prob f (f ω) - 1) =
      ∑ ω, P.p ω * (q (f ω) / P.prob f (f ω)) - 1 := by
    simp_rw [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, P.sum_one]
  have h4 : ∑ ω, P.p ω * -Real.log (P.prob f (f ω)) =
      ∑ ω, P.p ω * -Real.log (q (f ω)) +
        ∑ ω, P.p ω * (Real.log (q (f ω)) - Real.log (P.prob f (f ω))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  unfold ent expect
  linarith

lemma ent_nonneg (f : Ω → β) : 0 ≤ P.ent f := by
  unfold ent expect
  refine Finset.sum_nonneg fun ω _ => ?_
  rcases (P.nonneg ω).eq_or_lt with h | h
  · rw [← h]; simp
  · have h2 := P.prob_pos f ω h
    have h3 := Real.log_nonpos h2.le (P.prob_le_one f (f ω))
    exact mul_nonneg h.le (by linarith)

/-- `H(f) ≤ log |B|` for any finset `B` containing the range of `f`. -/
theorem ent_le_log (f : Ω → β) (B : Finset β) (hB : ∀ ω, f ω ∈ B) (hne : B.Nonempty) :
    P.ent f ≤ Real.log B.card := by
  have hc : (0 : ℝ) < B.card := by exact_mod_cast hne.card_pos
  have hq1 : ∑ _b ∈ B, (1 / (B.card : ℝ)) ≤ 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have := hc.ne'
    exact le_of_eq (by field_simp)
  have h := P.gibbs f (fun _ => 1 / (B.card : ℝ)) B hB (fun _ => (one_div_pos.mpr hc).le) hq1
    (fun _ _ => one_div_pos.mpr hc)
  refine h.trans (le_of_eq ?_)
  show P.expect (fun _ => -Real.log (1 / (B.card : ℝ))) = _
  rw [P.expect_const, one_div, Real.log_inv, neg_neg]

/-- **Data processing.** If `g` is determined by `f`, then `H(g) ≤ H(f)`. -/
theorem ent_le_of_determined {f : Ω → β} {g : Ω → γ}
    (h : ∀ ω ω', f ω' = f ω → g ω' = g ω) : P.ent g ≤ P.ent f := by
  unfold ent expect
  refine Finset.sum_le_sum fun ω _ => ?_
  rcases (P.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h1 := P.prob_mono (f := f) (g := g) ω (h ω)
    have h2 := P.prob_pos f ω h0
    have h3 := Real.log_le_log h2 h1
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le

/-- `H(φ ∘ f) ≤ H(f)`. -/
theorem ent_comp_le (f : Ω → β) (φ : β → γ) : P.ent (fun ω => φ (f ω)) ≤ P.ent f :=
  P.ent_le_of_determined fun ω ω' h => by simp [h]

theorem ent_le_jnt_left (f : Ω → β) (g : Ω → γ) : P.ent f ≤ P.ent (jnt f g) :=
  P.ent_le_of_determined fun ω ω' h => by
    have := congrArg Prod.fst h
    simpa [jnt] using this

theorem ent_le_jnt_right (f : Ω → β) (g : Ω → γ) : P.ent g ≤ P.ent (jnt f g) :=
  P.ent_le_of_determined fun ω ω' h => by
    have := congrArg Prod.snd h
    simpa [jnt] using this

theorem ent_jnt_comm (f : Ω → β) (g : Ω → γ) : P.ent (jnt f g) = P.ent (jnt g f) := by
  apply le_antisymm
  · exact P.ent_le_of_determined fun ω ω' h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [jnt] at h1 h2 ⊢
      rw [h1, h2]
  · exact P.ent_le_of_determined fun ω ω' h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [jnt] at h1 h2 ⊢
      rw [h1, h2]

/-- `H(f, φ ∘ f) = H(f)`. -/
theorem ent_jnt_comp (f : Ω → β) (φ : β → γ) : P.ent (jnt f fun ω => φ (f ω)) = P.ent f := by
  apply le_antisymm
  · exact P.ent_le_of_determined fun ω ω' h => by simp [jnt, h]
  · exact P.ent_le_jnt_left _ _

/-- **Subadditivity.** `H(f, g) ≤ H(f) + H(g)`. -/
theorem ent_jnt_le (f : Ω → β) (g : Ω → γ) : P.ent (jnt f g) ≤ P.ent f + P.ent g := by
  let Af : Finset β := Finset.univ.image f
  let Ag : Finset γ := Finset.univ.image g
  have hAf : ∀ ω, f ω ∈ Af := fun ω => Finset.mem_image_of_mem f (Finset.mem_univ ω)
  have hAg : ∀ ω, g ω ∈ Ag := fun ω => Finset.mem_image_of_mem g (Finset.mem_univ ω)
  have h := P.gibbs (jnt f g) (fun x => P.prob f x.1 * P.prob g x.2) (Af ×ˢ Ag)
    (fun ω => Finset.mem_product.mpr ⟨hAf ω, hAg ω⟩)
    (fun x => mul_nonneg (P.prob_nonneg _ _) (P.prob_nonneg _ _))
    (by
      rw [Finset.sum_product]
      show ∑ a ∈ Af, ∑ b ∈ Ag, P.prob f a * P.prob g b ≤ 1
      rw [← Finset.sum_mul_sum, P.sum_prob f Af hAf, P.sum_prob g Ag hAg]
      norm_num)
    (fun ω hω => mul_pos (P.prob_pos f ω hω) (P.prob_pos g ω hω))
  refine h.trans (le_of_eq ?_)
  unfold ent expect
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (P.nonneg ω).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have h1 := (P.prob_pos f ω h0).ne'
    have h2 := (P.prob_pos g ω h0).ne'
    show P.p ω * -Real.log (P.prob f (f ω) * P.prob g (g ω)) = _
    rw [Real.log_mul h1 h2]
    ring

lemma sum_sum_div {α δ : Type*} (A : Finset α) (B : Finset δ) (u : α → ℝ) (v : δ → ℝ) (z : ℝ) :
    ∑ a ∈ A, ∑ b ∈ B, u a * v b / z = (∑ a ∈ A, u a) * (∑ b ∈ B, v b) / z := by
  rw [Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]

/-- **Strong subadditivity.** `H(t, f, g) + H(t) ≤ H(t, f) + H(t, g)`. -/
theorem ent_jnt_add_le (t : Ω → γ) (f : Ω → β) {δ : Type*} (g : Ω → δ) :
    P.ent (jnt t (jnt f g)) + P.ent t ≤ P.ent (jnt t f) + P.ent (jnt t g) := by
  let Ac : Finset γ := Finset.univ.image t
  let Af : Finset β := Finset.univ.image f
  let Ag : Finset δ := Finset.univ.image g
  have hAc : ∀ ω, t ω ∈ Ac := fun ω => Finset.mem_image_of_mem t (Finset.mem_univ ω)
  have hAf : ∀ ω, f ω ∈ Af := fun ω => Finset.mem_image_of_mem f (Finset.mem_univ ω)
  have hAg : ∀ ω, g ω ∈ Ag := fun ω => Finset.mem_image_of_mem g (Finset.mem_univ ω)
  let q : γ × (β × δ) → ℝ := fun x =>
    P.prob (jnt t f) (x.1, x.2.1) * P.prob (jnt t g) (x.1, x.2.2) / P.prob t x.1
  have hq0 : ∀ x, 0 ≤ q x := fun x =>
    div_nonneg (mul_nonneg (P.prob_nonneg _ _) (P.prob_nonneg _ _)) (P.prob_nonneg _ _)
  have hq1 : ∑ x ∈ Ac ×ˢ (Af ×ˢ Ag), q x ≤ 1 := by
    rw [Finset.sum_product]
    have hc : ∀ c ∈ Ac, ∑ y ∈ Af ×ˢ Ag, q (c, y) = P.prob t c := by
      intro c _
      rw [Finset.sum_product]
      simp only [q]
      rw [sum_sum_div, P.sum_prob_jnt t f Af hAf c, P.sum_prob_jnt t g Ag hAg c,
        mul_self_div_self]
    exact (Finset.sum_congr rfl hc).trans_le (le_of_eq (P.sum_prob t Ac hAc))
  have hpos : ∀ ω, 0 < P.p ω → 0 < q (jnt t (jnt f g) ω) := by
    intro ω hω
    exact div_pos (mul_pos (P.prob_pos (jnt t f) ω hω) (P.prob_pos (jnt t g) ω hω))
      (P.prob_pos t ω hω)
  have h := P.gibbs (jnt t (jnt f g)) q (Ac ×ˢ (Af ×ˢ Ag))
    (fun ω => Finset.mem_product.mpr ⟨hAc ω, Finset.mem_product.mpr ⟨hAf ω, hAg ω⟩⟩) hq0 hq1 hpos
  have e : P.expect (fun ω => -Real.log (q (jnt t (jnt f g) ω))) =
      P.ent (jnt t f) + P.ent (jnt t g) - P.ent t := by
    unfold ent expect
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rcases (P.nonneg ω).eq_or_lt with h0 | h0
    · rw [← h0]; simp
    · have h1 : 0 < P.prob (jnt t f) (t ω, f ω) := P.prob_pos (jnt t f) ω h0
      have h2 : 0 < P.prob (jnt t g) (t ω, g ω) := P.prob_pos (jnt t g) ω h0
      have h3 : 0 < P.prob t (t ω) := P.prob_pos t ω h0
      show P.p ω * -Real.log (P.prob (jnt t f) (t ω, f ω) * P.prob (jnt t g) (t ω, g ω) /
        P.prob t (t ω)) = P.p ω * -Real.log (P.prob (jnt t f) (t ω, f ω)) +
          P.p ω * -Real.log (P.prob (jnt t g) (t ω, g ω)) - P.p ω * -Real.log (P.prob t (t ω))
      rw [Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
      ring
  linarith

/-- **Conditional subadditivity.** `H(f, g | t) ≤ H(f | t) + H(g | t)`. -/
theorem condEnt_jnt_le (f : Ω → β) {δ : Type*} (g : Ω → δ) (t : Ω → γ) :
    P.condEnt (jnt f g) t ≤ P.condEnt f t + P.condEnt g t := by
  unfold condEnt
  have h := P.ent_jnt_add_le t f g
  rw [P.ent_jnt_comm (jnt f g) t, P.ent_jnt_comm f t, P.ent_jnt_comm g t]
  linarith

lemma condEnt_nonneg (f : Ω → β) (t : Ω → γ) : 0 ≤ P.condEnt f t := by
  unfold condEnt
  have := P.ent_le_jnt_right f t
  linarith

/-- **Decoding inequality (one message).** If `Y` is determined by `(M, t)`, then
`H(Y | t) ≤ H(M | t)`. -/
theorem condEnt_le_of_determined {δ γ' : Type*} {Y : Ω → β} {M : Ω → δ} {t : Ω → γ'}
    (h : ∀ ω ω', M ω' = M ω → t ω' = t ω → Y ω' = Y ω) : P.condEnt Y t ≤ P.condEnt M t := by
  unfold condEnt
  have : P.ent (jnt Y t) ≤ P.ent (jnt M t) := by
    refine P.ent_le_of_determined fun ω ω' hh => ?_
    have h1 := congrArg Prod.fst hh
    have h2 := congrArg Prod.snd hh
    simp only [jnt] at h1 h2 ⊢
    rw [h h1 h2, h2]
  linarith

end FinProb

end Entropy
end LocalCount.Level
