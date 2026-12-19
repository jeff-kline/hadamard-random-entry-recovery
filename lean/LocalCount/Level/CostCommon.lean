import LocalCount.Level.MessageChain
import LocalCount.Level.EntropyBounds

/-!
# Tools for the per-message cost bounds (plan item E3d)

* `condEnt_le_log_inv` : the fibre bound `H(f | g) ≤ 𝔼 log |B|` with `B` a function of the outcome
  that is constant on the fibres of `g` (so the prefix `pre` can be used without extracting data).
* `condEnt_le_ent`, `expect_mono`, `expect_mul_const`, `expect_coord`.
* `log_card_piFinset` : `log |∏ S_i| = ∑ log |S_i|`.
* `mseq_*` : equality of the prefix `M_0..M_{j-1}` gives equality of the individual messages.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy

/-- `log |∏_i S_i| = ∑_i log |S_i|`, given one element of the product. -/
theorem log_card_piFinset {c : ℕ} {α : Type*} (S : Fin c → Finset α) (x : Fin c → α)
    (hx : ∀ i, x i ∈ S i) :
    Real.log ((Fintype.piFinset S).card : ℝ) = ∑ i, Real.log ((S i).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod, Real.log_prod]
  intro i _
  have : 0 < (S i).card := Finset.card_pos.mpr ⟨x i, hx i⟩
  exact_mod_cast this.ne'

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω) {β γ : Type*}

/-- **Fibre counting with a prefix-invariant bound set.** -/
theorem condEnt_le_log_inv (f : Ω → β) (g : Ω → γ) (B : Ω → Finset β)
    (hB : ∀ ω, f ω ∈ B ω) (hinv : ∀ ω ω', g ω' = g ω → B ω' = B ω) :
    P.condEnt f g ≤ P.expect fun ω => Real.log ((B ω).card : ℝ) := by
  let B' : γ → Finset β := fun x => if h : ∃ ω, g ω = x then B h.choose else ∅
  have key : ∀ ω, B' (g ω) = B ω := by
    intro ω
    have h : ∃ ω', g ω' = g ω := ⟨ω, rfl⟩
    have e : B' (g ω) = B h.choose := dif_pos h
    rw [e]
    exact hinv ω h.choose h.choose_spec
  have := P.condEnt_le_log_fibre f g B' (fun ω => by rw [key]; exact hB ω)
  simpa only [key] using this

theorem condEnt_le_ent (f : Ω → β) (g : Ω → γ) : P.condEnt f g ≤ P.ent f := by
  have e : P.condEnt f g = P.ent (jnt f g) - P.ent g := rfl
  have := P.ent_jnt_le f g
  linarith

theorem expect_mono (f g : Ω → ℝ) (h : ∀ ω, f ω ≤ g ω) : P.expect f ≤ P.expect g := by
  unfold expect
  exact Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

theorem expect_mul_const (f : Ω → ℝ) (a : ℝ) :
    P.expect (fun ω => f ω * a) = P.expect f * a := by
  unfold expect
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

/-- The law of one coordinate of the product. -/
theorem expect_coord {Ω₀ : Type*} [Fintype Ω₀] (P₀ : FinProb Ω₀) (c : ℕ) (i : Fin c)
    (F : Ω₀ → ℝ) : (P₀.pi c).expect (fun ω => F (ω i)) = P₀.expect F := by
  have := expect_pi_indep P₀ c i F (fun _ => 1) (fun _ _ => rfl)
  simpa [expect_const] using this

/-- Two distinct coordinates are independent. -/
theorem expect_pair {Ω₀ : Type*} [Fintype Ω₀] (P₀ : FinProb Ω₀) (c : ℕ) (h h' : Fin c)
    (hne : h ≠ h') (F : Ω₀ → ℝ) :
    (P₀.pi c).expect (fun ω => F (ω h) * F (ω h')) = P₀.expect F * P₀.expect F := by
  have := expect_pi_indep P₀ c h F (fun ω => F (ω h'))
    (fun ω a => by rw [Function.update_of_ne hne.symm])
  rw [expect_coord] at this
  exact this

end FinProb
end Entropy

namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}
variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

lemma mseq_Z {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 1 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    Zfin ω' = Zfin ω := by
  simpa [Mseq] using h 0 (by omega)

lemma mseq_signs {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 2 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msgSigns ω' = msgSigns ω := by
  have h1 : msgSigns ω' = msgSigns ω ∧ msgFlags bad D ω' = msgFlags bad D ω := by
    simpa [Mseq] using h 1 (by omega)
  exact h1.1

lemma mseq_flags {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 2 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msgFlags bad D ω' = msgFlags bad D ω := by
  have h1 : msgSigns ω' = msgSigns ω ∧ msgFlags bad D ω' = msgFlags bad D ω := by
    simpa [Mseq] using h 1 (by omega)
  exact h1.2

lemma mseq_3 {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 3 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msg3 D ω' = msg3 D ω := by
  simpa [Mseq] using h 2 (by omega)

lemma mseq_4 {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 4 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msg4 bad D ω' = msg4 bad D ω := by
  simpa [Mseq] using h 3 (by omega)

lemma mseq_5 {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 5 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msg5 bad Iof D ω' = msg5 bad Iof D ω := by
  simpa [Mseq] using h 4 (by omega)

lemma mseq_6 {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 6 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msg6 bad Iof Uf D ω' = msg6 bad Iof Uf D ω := by
  simpa [Mseq] using h 5 (by omega)

lemma mseq_7 {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 7 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    msg7 bad Iof Uf D ρ0 ω' = msg7 bad Iof Uf D ρ0 ω := by
  simpa [Mseq] using h 6 (by omega)

/-- `K` is determined by the prefix `M_0 .. M_2`. -/
lemma kset_of_prefix {ω ω' : Fin c → Ω0 ν} {j : ℕ} (hj : 3 ≤ j)
    (h : ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i) :
    Kset ν D ω' = Kset ν D ω := by
  rw [Kset_eq, Kset_eq, mseq_Z bad Iof Uf D ρ0 (by omega) h, mseq_3 bad Iof Uf D ρ0 hj h]

lemma flag_true_iff (ω : Fin c → Ω0 ν) (i : Fin c) :
    msgFlags bad D ω i = true ↔ bad (T0 (ω i)) (Jset ν D i ω) := by
  simp [msgFlags]

/-- Equal prefixes give equal types and equal earlier messages (unpacked form). -/
lemma pre_unpack {ω ω' : Fin c → Ω0 ν} {j : ℕ}
    (h : pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) j ω' =
      pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) j ω) :
    tvec ω' = tvec ω ∧ ∀ i, i < j → Mseq bad Iof Uf D ρ0 ω' i = Mseq bad Iof Uf D ρ0 ω i :=
  (pre_eq_iff _ _ _ _ _).1 h

end Experiment
end LocalCount.Level
