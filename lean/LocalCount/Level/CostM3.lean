import LocalCount.Level.CostCommon

/-!
# Cost of `M3` (plan item E3d)

`msg3 D ω` is the set `E` of coordinates `j ∉ D` with `Z(j) = 0` but some `Y_h(j) ≠ 0`. Each such `j`
has two distinct draws `h ≠ h'` with `Y_h(j) ≠ 0 ≠ Y_{h'}(j)` (otherwise `Z(j) = ±Y_h(j) ≠ 0`), so
`𝔼|E| ≤ ∑_{j ∉ D} c² p_j²` by a union bound over ordered pairs and independence of two coordinates
of the product law. With `p_j ≤ θ` for `j ∉ D` this gives `𝔼|E| ≤ c² θ w`; `ent_subset_le` then gives
`H(E) ≤ s log(e m / s)` for any `s ≥ c² θ w` with `0 < s ≤ m / 2`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-- Indicator that `Y(j) ≠ 0` for one draw. -/
def ind (ω : Ω0 ν) (j : Fin m) : ℝ := if Y0 ω j ≠ 0 then 1 else 0

lemma ind_nonneg (ω : Ω0 ν) (j : Fin m) : 0 ≤ ind ω j := by
  unfold ind
  split_ifs <;> norm_num

/-- The pair indicator `1[h ≠ h'] · 1[Y_h(j) ≠ 0] · 1[Y_{h'}(j) ≠ 0]`. -/
def trm (ω : Fin c → Ω0 ν) (j : Fin m) (h h' : Fin c) : ℝ :=
  if h ≠ h' then ind (ω h) j * ind (ω h') j else 0

lemma trm_nonneg (ω : Fin c → Ω0 ν) (j : Fin m) (h h' : Fin c) : 0 ≤ trm ω j h h' := by
  unfold trm
  split_ifs
  · exact mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)
  · exact le_rfl

lemma pj_eq_expect_ind (ν : TypeDist Zs k u) (j : Fin m) :
    pj ν j = (P0 ν).expect (fun a => ind a j) := rfl

/-- If `Z(j) = 0` and `Y_i(j) ≠ 0` then another draw is nonzero at `j`. -/
lemma exists_other (ω : Fin c → Ω0 ν) (j : Fin m) (i : Fin c) (hZ : Zfin ω j = 0)
    (hi : Y0 (ω i) j ≠ 0) : ∃ h, h ≠ i ∧ Y0 (ω h) j ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  apply hi
  have e : Zfin ω j = sg (gb (yseq ω) i.1) * Y0 (ω i) j := by
    rw [Zfin_eq, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [smul_eq_mul]
    · intro h _ hne
      simp [hcon h hne]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [hZ] at e
  have hsg : sg (gb (yseq ω) i.1) ≠ 0 := by
    unfold sg
    split_ifs <;> norm_num
  exact (mul_eq_zero.mp e.symm).resolve_left hsg

/-- The pointwise union bound `|E| ≤ ∑_{j ∉ D} ∑_{h ≠ h'} 1[Y_h(j) ≠ 0] 1[Y_{h'}(j) ≠ 0]`. -/
lemma msg3_card_le (D : Finset (Fin m)) (ω : Fin c → Ω0 ν) :
    ((msg3 D ω).card : ℝ) ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ D), ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h' := by
  have hT : ∀ j ∈ msg3 D ω, (1 : ℝ) ≤ ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h' := by
    intro j hj
    have hj' : j ∉ D ∧ Zfin ω j = 0 ∧ ∃ i, Y0 (ω i) j ≠ 0 := by
      simpa [msg3] using hj
    obtain ⟨_, hZ, i, hi⟩ := hj'
    obtain ⟨h0, hne, hh0⟩ := exists_other ω j i hZ hi
    have hterm : trm ω j i h0 = 1 := by
      unfold trm ind
      simp [hne.symm, hi, hh0]
    have h1 : (1 : ℝ) ≤ ∑ h' : Fin c, trm ω j i h' := by
      calc (1 : ℝ) = trm ω j i h0 := hterm.symm
        _ ≤ ∑ h' : Fin c, trm ω j i h' :=
          Finset.single_le_sum (f := fun h' => trm ω j i h') (fun h' _ => trm_nonneg ω j i h')
            (Finset.mem_univ h0)
    calc (1 : ℝ) ≤ ∑ h' : Fin c, trm ω j i h' := h1
      _ ≤ ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h' :=
        Finset.single_le_sum (f := fun h => ∑ h' : Fin c, trm ω j h h')
          (fun h _ => Finset.sum_nonneg fun h' _ => trm_nonneg ω j h h') (Finset.mem_univ i)
  have hsub : msg3 D ω ⊆ Finset.univ.filter (fun j => j ∉ D) := by
    intro j hj
    have hj' : j ∉ D ∧ Zfin ω j = 0 ∧ ∃ i, Y0 (ω i) j ≠ 0 := by
      simpa [msg3] using hj
    simpa using hj'.1
  calc ((msg3 D ω).card : ℝ) = ∑ j ∈ msg3 D ω, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ msg3 D ω, ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h' :=
      Finset.sum_le_sum fun j hj => hT j hj
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
      Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun h' _ => trm_nonneg ω j h h'

/-- `𝔼 trm ≤ p_j²`. -/
lemma expect_trm_le (ν : TypeDist Zs k u) (j : Fin m) (h h' : Fin c) :
    ((P0 ν).pi c).expect (fun ω => trm ω j h h') ≤ pj ν j ^ 2 := by
  by_cases hne : h = h'
  · have : ∀ ω : Fin c → Ω0 ν, trm ω j h h' = 0 := fun ω => by simp [trm, hne]
    simp only [this]
    rw [FinProb.expect_const]
    exact sq_nonneg _
  · have e : ∀ ω : Fin c → Ω0 ν, trm ω j h h' = ind (ω h) j * ind (ω h') j := fun ω => by
      simp [trm, hne]
    simp only [e]
    have hp := FinProb.expect_pair (P0 ν) c h h' hne (fun a => ind a j)
    refine le_of_eq ?_
    calc _ = (P0 ν).expect (fun a => ind a j) * (P0 ν).expect (fun a => ind a j) := hp
      _ = pj ν j ^ 2 := by rw [← pj_eq_expect_ind, sq]

/-- **`𝔼|E| ≤ ∑_{j ∉ D} c² p_j²`.** -/
theorem expect_card_msg3_le (ν : TypeDist Zs k u) (D : Finset (Fin m)) :
    ((P0 ν).pi c).expect (fun ω => ((msg3 D ω).card : ℝ)) ≤
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ D), (c : ℝ) ^ 2 * pj ν j ^ 2 := by
  have h1 : ((P0 ν).pi c).expect (fun ω => ((msg3 D ω).card : ℝ)) ≤
      ((P0 ν).pi c).expect (fun ω =>
        ∑ j ∈ Finset.univ.filter (fun j => j ∉ D), ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h') :=
    FinProb.expect_mono _ _ _ fun ω => msg3_card_le D ω
  refine h1.trans ?_
  rw [expect_finsum ((P0 ν).pi c) _ (fun j ω => ∑ h : Fin c, ∑ h' : Fin c, trm ω j h h')]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [expect_finsum ((P0 ν).pi c) _ (fun h ω => ∑ h' : Fin c, trm ω j h h')]
  have h2 : ∀ h : Fin c, ((P0 ν).pi c).expect (fun ω => ∑ h' : Fin c, trm ω j h h') ≤
      (c : ℝ) * pj ν j ^ 2 := by
    intro h
    rw [expect_finsum ((P0 ν).pi c) _ (fun h' ω => trm ω j h h')]
    calc ∑ h' : Fin c, ((P0 ν).pi c).expect (fun ω => trm ω j h h')
        ≤ ∑ _h' : Fin c, pj ν j ^ 2 := Finset.sum_le_sum fun h' _ => expect_trm_le ν j h h'
      _ = (c : ℝ) * pj ν j ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ h : Fin c, ((P0 ν).pi c).expect (fun ω => ∑ h' : Fin c, trm ω j h h')
      ≤ ∑ _h : Fin c, (c : ℝ) * pj ν j ^ 2 := Finset.sum_le_sum fun h _ => h2 h
    _ = (c : ℝ) ^ 2 * pj ν j ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- With `p_j ≤ θ` outside `D`: `𝔼|E| ≤ c² θ w`. -/
theorem expect_card_msg3_le_theta (ν : TypeDist Zs k u) (D : Finset (Fin m)) {θ : ℝ} (hθ : 0 ≤ θ)
    (hD : ∀ j, j ∉ D → pj ν j ≤ θ) :
    ((P0 ν).pi c).expect (fun ω => ((msg3 D ω).card : ℝ)) ≤ (c : ℝ) ^ 2 * θ * ((k : ℝ) * u) := by
  refine (expect_card_msg3_le ν D).trans ?_
  have h1 : ∀ j ∈ Finset.univ.filter (fun j => j ∉ D),
      (c : ℝ) ^ 2 * pj ν j ^ 2 ≤ (c : ℝ) ^ 2 * θ * pj ν j := by
    intro j hj
    have hj' : j ∉ D := by simpa using hj
    have h0 := pj_nonneg ν j
    have h2 := hD j hj'
    have : pj ν j ^ 2 ≤ θ * pj ν j := by nlinarith
    calc (c : ℝ) ^ 2 * pj ν j ^ 2 ≤ (c : ℝ) ^ 2 * (θ * pj ν j) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg _)
      _ = (c : ℝ) ^ 2 * θ * pj ν j := by ring
  calc ∑ j ∈ Finset.univ.filter (fun j => j ∉ D), (c : ℝ) ^ 2 * pj ν j ^ 2
      ≤ ∑ j ∈ Finset.univ.filter (fun j => j ∉ D), (c : ℝ) ^ 2 * θ * pj ν j :=
        Finset.sum_le_sum h1
    _ ≤ ∑ j : Fin m, (c : ℝ) ^ 2 * θ * pj ν j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
          mul_nonneg (mul_nonneg (sq_nonneg _) hθ) (pj_nonneg ν j)
    _ = (c : ℝ) ^ 2 * θ * ∑ j, pj ν j := by rw [← Finset.mul_sum]
    _ ≤ (c : ℝ) ^ 2 * θ * ((k : ℝ) * u) :=
        mul_le_mul_of_nonneg_left (sum_pj_le ν) (mul_nonneg (sq_nonneg _) hθ)

variable (bad : TypeT Zs k u → Finset (Fin m) → Prop)
  (Iof : TypeT Zs k u → Finset (Fin m) → Finset (Fin k)) (Uf : Sub m → Sub m)
  (D : Finset (Fin m)) (ρ0 : ℝ)

/-- **Cost of `M3`.** If `p_j ≤ θ` for `j ∉ D`, and `s ≥ c² θ w` with `0 < s ≤ m/2`, then
`H(M3 | T, M1, M2) ≤ s log(e m / s)`. -/
theorem cost3 {θ s : ℝ} (hθ : 0 ≤ θ) (hD : ∀ j, j ∉ D → pj ν j ≤ θ)
    (hs : (c : ℝ) ^ 2 * θ * ((k : ℝ) * u) ≤ s) (hs0 : 0 < s) (hsm : s ≤ m / 2) :
    ((P0 ν).pi c).condEnt (fun ω => Mseq bad Iof Uf D ρ0 ω 2)
      (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 2) ≤
      s * Real.log (Real.exp 1 * m / s) := by
  have h1 := ((P0 ν).pi c).condEnt_le_ent (fun ω => Mseq bad Iof Uf D ρ0 ω 2)
    (pre (tvec (c := c) (ν := ν)) (fun j ω => Mseq bad Iof Uf D ρ0 ω j) 2)
  have h2 : ((P0 ν).pi c).ent (fun ω => Mseq bad Iof Uf D ρ0 ω 2) ≤
      ((P0 ν).pi c).ent (msg3 (ν := ν) (c := c) D) :=
    ((P0 ν).pi c).ent_comp_le (msg3 (ν := ν) (c := c) D)
      (fun E => (Sum.inr (Sum.inr (Sum.inl E)) : Msg m k c))
  have hE : ((P0 ν).pi c).expect (fun ω => ((msg3 D ω).card : ℝ)) ≤ s :=
    (expect_card_msg3_le_theta ν D hθ hD).trans hs
  have h3 := ((P0 ν).pi c).ent_subset_le (msg3 (ν := ν) (c := c) D) s hs0 hsm hE
  linarith

end Experiment
end LocalCount.Level
