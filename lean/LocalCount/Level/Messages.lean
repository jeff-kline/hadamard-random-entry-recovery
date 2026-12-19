import LocalCount.Level.ExperimentZ
import LocalCount.Level.EntropyUniform
import LocalCount.Level.Pivot

/-!
# The messages of Lemma 3.2 and the decoding lemma (plan items E3a(iii), E3c)

The messages `M1`–`M8` are defined as functions of the experiment outcome `ω : Fin c → Ω0 ν`. They
are parametrized by data that the decoder is allowed to know:

* `bad : TypeT → Finset (Fin m) → Prop` (the paper: "`T_i` is bad on `J_i`"),
* `Iof τ J` (the paper: the lexicographically first witness `I`),
* `Uf : Sub m → Sub m` (the paper: `W ↦ U_{√R}(W)`),
* the set `D` and the threshold `ρ0` (the paper: `ρ = e^{-a/8}`).

The decoding lemma `decode_all` holds for every choice of these parameters: equal types and equal
messages give equal values `Y_1, …, Y_c`.

Per the design principle of the plan, a message may be the data itself, its cost being a fibre
count: `msg4` is `Y_i` (bad `i`), `msg5` is `(I_i, b_i)`, `msg6` is the coset `Y_i + U'_i`
(as a subset of `ℚ^m`), `msg7` is the vector of corrections at pivots, `msg8` is `Y_i` restricted
to `D`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level

namespace Entropy

/-- `q_j(y)` depends only on `y` at the earlier coordinates of `S`. -/
lemma qcond_congr {n : ℕ} (F : Finset (Fin n → ℤ)) (S : Finset (Fin n)) (j : Fin n)
    (y y' : Fin n → ℤ) (h : ∀ k ∈ S, (k : ℕ) < j.val → y k = y' k) :
    qcond F S j y = qcond F S j y' := by
  have e : ∀ y'' : Fin n → ℤ, ((∀ k ∈ S, (k : ℕ) < j.val → y'' k = y k) ↔
      (∀ k ∈ S, (k : ℕ) < j.val → y'' k = y' k)) := by
    intro y''
    constructor
    · intro hh k hk hkj
      exact (hh k hk hkj).trans (h k hk hkj)
    · intro hh k hk hkj
      exact (hh k hk hkj).trans (h k hk hkj).symm
  unfold qcond
  congr 1
  · exact Finset.sum_congr rfl fun y'' _ => if_congr (and_congr (e y'') Iff.rfl) rfl rfl
  · exact Finset.sum_congr rfl fun y'' _ => if_congr (e y'') rfl rfl

end Entropy

namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-! ## E3a(iii): the law of the type -/

/-- `ℙ(T = T ω) = ν(T ω)`. -/
lemma prob_T0 (ν : TypeDist Zs k u) (ω : Ω0 ν) : (P0 ν).prob T0 (T0 ω) = ν.wt (T0 ω) := by
  have h : (P0 ν).expect (fun ω' => if T0 ω' = T0 ω then (1 : ℝ) else 0) =
      ∑ τ ∈ ν.supp, ν.wt τ * (if τ = T0 ω then (1 : ℝ) else 0) :=
    expect_P0 ν (fun τ => if τ = T0 ω then (1 : ℝ) else 0)
  have e : (P0 ν).prob T0 (T0 ω) =
      (P0 ν).expect (fun ω' => if T0 ω' = T0 ω then (1 : ℝ) else 0) := by
    unfold FinProb.prob FinProb.expect
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases hc : T0 ω' = T0 ω
    · simp [hc]
    · simp [hc]
  rw [e, h, Finset.sum_eq_single (T0 ω)]
  · simp
  · intro τ _ hne
    simp [hne]
  · intro hn
    exact absurd ω.1.2 hn

/-! ## The decoder's guess `Ŷ_i(j)` -/

/-- The values of a type. -/
def typeVals (τ : TypeT Zs k u) : Finset (IVec m) := τ.reps.image Rep.val

/-- `Ŷ_i(j) = 0` if `q_{ij} < ρ0`, else `τ_i Z(j)`; `q_{ij}` is computed from the type and the
earlier coordinates outside `D`. -/
def guessF (τ : TypeT Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) (s : ℤ) (Z : IVec m) (j : Fin m)
    (y : IVec m) : ℤ :=
  if qcond (typeVals τ) (Finset.univ \ D) j y < ρ0 then 0 else s * Z j

lemma guessF_congr (τ : TypeT Zs k u) (D : Finset (Fin m)) (ρ0 : ℝ) (s : ℤ) (Z : IVec m)
    (j : Fin m) (y y' : IVec m) (h : ∀ j', j' < j → j' ∉ D → y j' = y' j') :
    guessF τ D ρ0 s Z j y = guessF τ D ρ0 s Z j y' := by
  have hq : qcond (typeVals τ) (Finset.univ \ D) j y = qcond (typeVals τ) (Finset.univ \ D) j y' := by
    apply qcond_congr
    intro k' hk hkj
    have hk' : k' ∉ D := (Finset.mem_sdiff.mp hk).2
    exact h k' hkj hk'
  unfold guessF
  rw [hq]

/-- The corrections at pivots: `y j - Ŷ(j)` at a pivot `j` of `U`, and `0` elsewhere. -/
def corr (τ : TypeT Zs k u) (U : Sub m) (D : Finset (Fin m)) (ρ0 : ℝ) (s : ℤ) (Z y : IVec m) :
    Fin m → ℤ :=
  fun j => if Pivot.IsPivot U D j then y j - guessF τ D ρ0 s Z j y else 0

/-! ## The messages -/

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

/-- (M2) the greedy signs. -/
def msgSigns (ω : Fin c → Ω0 ν) : Fin c → Bool := fun i => gb (yseq ω) i.1

/-- (M2) the bad flags. -/
def msgFlags (ω : Fin c → Ω0 ν) : Fin c → Bool :=
  fun i => decide (bad (T0 (ω i)) (Jset ν D i ω))

/-- (M3) the set `E` of coordinates outside `D` with `Z(j) = 0` but some `Y_h(j) ≠ 0`. -/
def msg3 (ω : Fin c → Ω0 ν) : Finset (Fin m) :=
  Finset.univ.filter fun j => j ∉ D ∧ Zfin ω j = 0 ∧ ∃ i, Y0 (ω i) j ≠ 0

/-- (M4) the bad `Y_i`, explicitly. -/
def msg4 (ω : Fin c → Ω0 ν) (i : Fin c) : IVec m :=
  if bad (T0 (ω i)) (Jset ν D i ω) then Y0 (ω i) else 0

/-- (M5) `(I_i, b_i)` for good `i`. -/
def msg5 (ω : Fin c → Ω0 ν) (i : Fin c) : Finset (Fin k) × IVec m :=
  if bad (T0 (ω i)) (Jset ν D i ω) then (∅, 0) else
    (Iof (T0 (ω i)) (Jset ν D i ω),
      (R0 (ω i)).part (Iof (T0 (ω i)) (Jset ν D i ω)))

/-- The space `V_{I,b}` of the type, from the pair `(I, b)`. -/
def Vp (τ : TypeT Zs k u) (p : Finset (Fin k) × IVec m) : Sub m := τ.V p.1 p.2

/-- `U'_i = U_{√R}(V_i ∩ E_K)`, as computed from the types and the messages `M1`–`M5`. -/
def Usp (ω : Fin c → Ω0 ν) (i : Fin c) : Sub m :=
  Uf (Vp (T0 (ω i)) (msg5 bad Iof D ω i) ⊓ E (Kset ν D ω))

/-- (M6) the coset `Y_i + U'_i`, for good `i`. -/
def msg6 (ω : Fin c → Ω0 ν) (i : Fin c) : Set (Vec m) :=
  if bad (T0 (ω i)) (Jset ν D i ω) then ∅
  else {v | toVec (Y0 (ω i)) - v ∈ Usp bad Iof Uf D ω i}

/-- (M7) the corrections at pivots, for good `i`. -/
def msg7 (ω : Fin c → Ω0 ν) (i : Fin c) : Fin m → ℤ :=
  if bad (T0 (ω i)) (Jset ν D i ω) then 0 else
    corr (T0 (ω i)) (Usp bad Iof Uf D ω i) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) (Y0 (ω i))

/-- (M8) the entries of `Y_i` in `D`. -/
def msg8 (ω : Fin c → Ω0 ν) (i : Fin c) : Fin m → ℤ :=
  fun j => if j ∈ D then Y0 (ω i) j else 0

/-- All messages `M1`–`M8` (`M1 = Z`, `M2 = (signs, flags)`). -/
def msgAll (ω : Fin c → Ω0 ν) :=
  (Zfin ω, msgSigns ω, msgFlags bad D ω, msg3 D ω, msg4 bad D ω, msg5 bad Iof D ω,
    msg6 bad Iof Uf D ω, msg7 bad Iof Uf D ρ0 ω, msg8 D ω)

/-! ## `K` is determined by `D`, `Z`, `E` -/

lemma exists_of_Zfin_ne (ω : Fin c → Ω0 ν) (j : Fin m) (h : Zfin ω j ≠ 0) :
    ∃ i, Y0 (ω i) j ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply h
  rw [Zfin_eq, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by simp [hcon i]

/-- `K = D ∪ supp Z ∪ E`. -/
lemma Kset_eq (ω : Fin c → Ω0 ν) : Kset ν D ω = D ∪ suppV (Zfin ω) ∪ msg3 D ω := by
  ext j
  have hK : j ∈ Kset ν D ω ↔ j ∈ D ∨ ∃ i, Y0 (ω i) j ≠ 0 := by
    simp [Kset, suppV]
  have hE : j ∈ msg3 D ω ↔ (j ∉ D ∧ Zfin ω j = 0 ∧ ∃ i, Y0 (ω i) j ≠ 0) := by
    simp [msg3]
  have hS : j ∈ suppV (Zfin ω) ↔ Zfin ω j ≠ 0 := by simp [suppV]
  rw [hK, Finset.mem_union, Finset.mem_union, hE, hS]
  constructor
  · rintro (hD | hex)
    · exact Or.inl (Or.inl hD)
    · by_cases hz : Zfin ω j = 0
      · by_cases hD : j ∈ D
        · exact Or.inl (Or.inl hD)
        · exact Or.inr ⟨hD, hz, hex⟩
      · exact Or.inl (Or.inr hz)
  · rintro ((hD | hz) | ⟨_, _, hex⟩)
    · exact Or.inl hD
    · exact Or.inr (exists_of_Zfin_ne ω j hz)
    · exact Or.inr hex

/-! ## Decoding -/

/-- **Decoding of one index.** -/
theorem decode_index {ω ω' : Fin c → Ω0 ν} (i : Fin c)
    (ht : T0 (ω' i) = T0 (ω i)) (hK : Kset ν D ω' = Kset ν D ω) (hZ : Zfin ω' = Zfin ω)
    (hs : gb (yseq ω') i.1 = gb (yseq ω) i.1)
    (hb : decide (bad (T0 (ω' i)) (Jset ν D i ω')) = decide (bad (T0 (ω i)) (Jset ν D i ω)))
    (h4 : msg4 bad D ω' i = msg4 bad D ω i) (h5 : msg5 bad Iof D ω' i = msg5 bad Iof D ω i)
    (h6 : msg6 bad Iof Uf D ω' i = msg6 bad Iof Uf D ω i)
    (h7 : msg7 bad Iof Uf D ρ0 ω' i = msg7 bad Iof Uf D ρ0 ω i)
    (h8 : msg8 D ω' i = msg8 D ω i) : Y0 (ω' i) = Y0 (ω i) := by
  have hb' : bad (T0 (ω' i)) (Jset ν D i ω') ↔ bad (T0 (ω i)) (Jset ν D i ω) := by
    simpa using hb
  by_cases hbad : bad (T0 (ω i)) (Jset ν D i ω)
  · have hbad' : bad (T0 (ω' i)) (Jset ν D i ω') := hb'.mpr hbad
    unfold msg4 at h4
    rw [if_pos hbad', if_pos hbad] at h4
    exact h4
  · have hbad' : ¬ bad (T0 (ω' i)) (Jset ν D i ω') := fun h => hbad (hb'.mp h)
    have hUsp : Usp bad Iof Uf D ω' i = Usp bad Iof Uf D ω i := by
      unfold Usp
      rw [ht, h5, hK]
    have hU : toVec (Y0 (ω i)) - toVec (Y0 (ω' i)) ∈ Usp bad Iof Uf D ω i := by
      unfold msg6 at h6
      rw [if_neg hbad', if_neg hbad, hUsp] at h6
      have hmem : toVec (Y0 (ω' i)) ∈
          {v : Vec m | toVec (Y0 (ω' i)) - v ∈ Usp bad Iof Uf D ω i} := by
        show toVec (Y0 (ω' i)) - toVec (Y0 (ω' i)) ∈ Usp bad Iof Uf D ω i
        rw [sub_self]
        exact Submodule.zero_mem _
      rw [h6] at hmem
      exact hmem
    have hpiv : ∀ j, Pivot.IsPivot (Usp bad Iof Uf D ω i) D j →
        Y0 (ω i) j - guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) j (Y0 (ω i)) =
        Y0 (ω' i) j - guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω) j (Y0 (ω' i)) := by
      intro j hj
      unfold msg7 at h7
      rw [if_neg hbad', if_neg hbad, ht, hs, hZ, hUsp] at h7
      have h9 := congrFun h7 j
      simp only [corr, hj, ↓reduceIte] at h9
      exact h9.symm
    have hdec := Pivot.decode_vec (Usp bad Iof Uf D ω i) D
      (guessF (T0 (ω i)) D ρ0 (sg (gb (yseq ω) i.1)) (Zfin ω))
      (fun j y y' h => guessF_congr (T0 (ω i)) D ρ0 _ _ j y y' h) (Y0 (ω i)) (Y0 (ω' i)) hU hpiv
    funext j
    by_cases hjD : j ∈ D
    · have h9 := congrFun h8 j
      simp only [msg8, hjD, ↓reduceIte] at h9
      exact h9
    · exact (hdec j hjD).symm

/-- **Decoding (Lemma 3.2, steps M1–M8).** Equal types and equal messages give equal values. -/
theorem decode_all {ω ω' : Fin c → Ω0 ν} (ht : ∀ i, T0 (ω' i) = T0 (ω i))
    (h : msgAll bad Iof Uf D ρ0 ω' = msgAll bad Iof Uf D ρ0 ω) : ∀ i, Y0 (ω' i) = Y0 (ω i) := by
  simp only [msgAll, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hK : Kset ν D ω' = Kset ν D ω := by
    rw [Kset_eq, Kset_eq, h1, h4]
  intro i
  exact decode_index bad Iof Uf D ρ0 i (ht i) hK h1 (congrFun h2 i) (congrFun h3 i)
    (congrFun h5 i) (congrFun h6 i) (congrFun h7 i) (congrFun h8 i) (congrFun h9 i)

/-- The decoding lemma in the form used by the entropy bounds: `(Y_i)_i` is a function of the types
and the messages. -/
theorem decode_determined :
    ∀ ω ω' : Fin c → Ω0 ν, msgAll bad Iof Uf D ρ0 ω' = msgAll bad Iof Uf D ρ0 ω →
      (fun i => T0 (ω' i)) = (fun i => T0 (ω i)) →
      (fun i => Y0 (ω' i)) = (fun i => Y0 (ω i)) := by
  intro ω ω' h ht
  exact funext (decode_all bad Iof Uf D ρ0 (fun i => congrFun ht i) h)

end Experiment
end LocalCount.Level
