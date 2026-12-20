import LocalCount.Level.Messages
import LocalCount.Level.EntropyFibre

/-!
# The message chain of Lemma 3.2 (plan item E3d, first part)

`Mseq` packs the eight messages into one ℕ-indexed family with values in one sum type `Msg`
(index `j ≥ 8` is junk). `decode_chain` is the decoding lemma in the form needed by
`FinProb.condEnt_le_sum_log`; `condEnt_Y_le_chain` states the resulting bound

  `H(Y_1..Y_c | T) ≤ ∑_{j<8} H(M_j | T, M_<j)`

for the experiment law `(P0 ν).pi c`. `cost1` and `cost2` bound the terms for `M1` and `M2`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-- The common type of all messages. -/
abbrev Msg (m k c : ℕ) : Type :=
  IVec m ⊕ (((Fin c → Bool) × (Fin c → Bool)) ⊕ (Finset (Fin m) ⊕ ((Fin c → IVec m) ⊕
    ((Fin c → Finset (Fin k) × IVec m) ⊕ ((Fin c → Set (Vec m)) ⊕
      ((Fin c → Fin m → ℤ) ⊕ (Fin c → Fin m → ℤ)))))))

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

/-- The messages `M1`–`M8` as one family (index `0..7`). -/
def Mseq (ω : Fin c → Ω0 ν) (j : ℕ) : Msg m k c :=
  match j with
  | 0 => Sum.inl (Zfin ω)
  | 1 => Sum.inr (Sum.inl (msgSigns ω, msgFlags bad D ω))
  | 2 => Sum.inr (Sum.inr (Sum.inl (msg3 D ω)))
  | 3 => Sum.inr (Sum.inr (Sum.inr (Sum.inl (msg4 bad D ω))))
  | 4 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (msg5 bad Iof D ω)))))
  | 5 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (msg6 bad Iof Uf D ω))))))
  | 6 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr
      (Sum.inl (msg7 bad Iof Uf D ρ0 ω)))))))
  | 7 => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (msg8 D ω)))))))
  | _ => Sum.inl 0

/-- The types of the `c` draws. -/
def tvec (ω : Fin c → Ω0 ν) : Fin c → TypeT Zs k u := fun i => T0 (ω i)

/-- The values of the `c` draws. -/
def Yvec (ω : Fin c → Ω0 ν) : Fin c → IVec m := fun i => Y0 (ω i)

/-- **Decoding in chain form.** Equal types and equal messages `M_0, …, M_7` give equal values. -/
theorem decode_chain : ∀ ω ω' : Fin c → Ω0 ν,
    (∀ j, j < 8 → Mseq bad Iof Uf D ρ0 ω' j = Mseq bad Iof Uf D ρ0 ω j) →
    tvec ω' = tvec ω → Yvec ω' = Yvec ω := by
  intro ω ω' h ht
  have h0 : Zfin ω' = Zfin ω := by simpa [Mseq] using h 0 (by norm_num)
  have h1 : msgSigns ω' = msgSigns ω ∧ msgFlags bad D ω' = msgFlags bad D ω := by
    simpa [Mseq] using h 1 (by norm_num)
  have h2 : msg3 D ω' = msg3 D ω := by simpa [Mseq] using h 2 (by norm_num)
  have h3 : msg4 bad D ω' = msg4 bad D ω := by simpa [Mseq] using h 3 (by norm_num)
  have h4 : msg5 bad Iof D ω' = msg5 bad Iof D ω := by simpa [Mseq] using h 4 (by norm_num)
  have h5 : msg6 bad Iof Uf D ω' = msg6 bad Iof Uf D ω := by simpa [Mseq] using h 5 (by norm_num)
  have h6 : msg7 bad Iof Uf D ρ0 ω' = msg7 bad Iof Uf D ρ0 ω := by
    simpa [Mseq] using h 6 (by norm_num)
  have h7 : msg8 D ω' = msg8 D ω := by simpa [Mseq] using h 7 (by norm_num)
  have hall : msgAll bad Iof Uf D ρ0 ω' = msgAll bad Iof Uf D ρ0 ω := by
    simp only [msgAll, Prod.mk.injEq]
    exact ⟨h0, h1.1, h1.2, h2, h3, h4, h5, h6, h7⟩
  exact decode_determined bad Iof Uf D ρ0 ω ω' hall ht

/-- **The decoding bound for the experiment.** `H(Y | T) ≤ ∑_{j<8} H(M_j | T, M_<j)`. -/
theorem condEnt_Y_le_chain :
    ((P0 ν).pi c).condEnt (Yvec (c := c) (ν := ν)) (tvec (c := c) (ν := ν)) ≤
      ∑ j ∈ Finset.range 8, ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω j)
        (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) j) :=
  ((P0 ν).pi c).condEnt_le_sum_prefix (tvec (c := c) (ν := ν))
    (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 8
    (fun ω ω' h ht => decode_chain bad Iof Uf D ρ0 ω ω' h ht)

/-- **Cost of `M1`.** `H(M1 | T) ≤ log |𝒴_{kc}|`, since `Z ∈ 𝒴_{kc}`. -/
theorem cost1 :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 0)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 0) ≤
      Real.log (((reps Zs (k * c) u).image Rep.val).card : ℝ) := by
  have h : ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 0)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 0) ≤
      ((P0 ν).pi c).expect (fun _ => Real.log
        ((((reps Zs (k * c) u).image Rep.val).image (Sum.inl : IVec m → Msg m k c)).card : ℝ)) :=
    ((P0 ν).pi c).condEnt_le_log_fibre _ _
      (fun _ => ((reps Zs (k * c) u).image Rep.val).image (Sum.inl : IVec m → Msg m k c))
      (fun ω => Finset.mem_image_of_mem (Sum.inl : IVec m → Msg m k c) (Zfin_mem ω))
  rw [FinProb.expect_const, Finset.card_image_of_injective _ Sum.inl_injective] at h
  exact h

/-- **Cost of `M2`.** `H(M2 | T) ≤ 2 c log 2`. -/
theorem cost2 :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 1)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 1) ≤
      2 * c * Real.log 2 := by
  let B : Finset (Msg m k c) :=
    (Finset.univ : Finset ((Fin c → Bool) × (Fin c → Bool))).image
      (fun p => (Sum.inr (Sum.inl p) : Msg m k c))
  have h : ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 1)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 1) ≤
      ((P0 ν).pi c).expect (fun _ => Real.log (B.card : ℝ)) :=
    ((P0 ν).pi c).condEnt_le_log_fibre _ _ (fun _ => B)
      (fun ω => Finset.mem_image_of_mem (fun p => (Sum.inr (Sum.inl p) : Msg m k c))
        (Finset.mem_univ (msgSigns ω, msgFlags bad D ω)))
  rw [FinProb.expect_const] at h
  refine h.trans ?_
  have hcard : B.card ≤ 2 ^ c * 2 ^ c := by
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset ((Fin c → Bool) × (Fin c → Bool))))
      (f := fun p => (Sum.inr (Sum.inl p) : Msg m k c))
    have h2 : Fintype.card ((Fin c → Bool) × (Fin c → Bool)) = 2 ^ c * 2 ^ c := by simp
    rw [Finset.card_univ, h2] at h1
    exact h1
  have hpos : 0 < B.card := Finset.card_pos.mpr
    ⟨Sum.inr (Sum.inl (fun _ => true, fun _ => true)),
      Finset.mem_image_of_mem (fun p => (Sum.inr (Sum.inl p) : Msg m k c))
        (Finset.mem_univ ((fun _ => true, fun _ => true) : (Fin c → Bool) × (Fin c → Bool)))⟩
  have hposR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hpos
  have hcardR : (B.card : ℝ) ≤ (2 : ℝ) ^ c * 2 ^ c := by exact_mod_cast hcard
  calc Real.log (B.card : ℝ) ≤ Real.log ((2 : ℝ) ^ c * 2 ^ c) := Real.log_le_log hposR hcardR
    _ = 2 * c * Real.log 2 := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        ring

end Experiment
end LocalCount.Level
