import LocalCount.Level.CostM3
import LocalCount.Level.CostM4
import LocalCount.Level.CostM6
import LocalCount.Level.CostM7
import LocalCount.Level.CostM8

/-!
# Bundling the message costs of Lemma 3.2 (round 14, plan item E3d, last part)

* `condEnt_Y_eq` : `H(Y_1..Y_c | T) = c ∑_τ ν(τ) log |τ|` for the experiment law (so `= c w L`).
* `IofG` : the witness `I` of goodness, chosen by `Classical.epsilon` (any witness will do, as `I`
  is transmitted).
* `bundle_bound` : with `bad = ¬ Good`, `Iof = IofG`, `Uf = U_{√R}`, `D = Dset ν (e^{-a/4}/c)` and
  `ρ₀ = e^{-a/8}`, the eight costs sum to an explicit bound on `H(Y | T)`. The hypotheses `hpiv`
  (at most `n = 2 (w + ⌊d₀⌋)` pivots), `hdel`, `hs` (all inputs of the cost lemmas) are derived
  here from `card_pivots_le`, `rank_coord_ext` and the definition of `D`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment
open Entropy

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ}

/-! ## Injectivity and the law of the types -/

lemma Ω0_ext {ν : TypeDist Zs k u} {a b : Ω0 ν} (hT : T0 a = T0 b) (hY : Y0 a = Y0 b) : a = b := by
  obtain ⟨⟨τ, hτ⟩, ⟨r, hr⟩⟩ := a
  obtain ⟨⟨τ', hτ'⟩, ⟨r', hr'⟩⟩ := b
  have hT' : τ = τ' := hT
  subst hT'
  have hY' : Rep.val r = Rep.val r' := hY
  have hr2 : r = r' := τ.inj hr hr' hY'
  subst hr2
  rfl

lemma prob_pi {Ω₀ : Type*} [Fintype Ω₀] (P₀ : FinProb Ω₀) (c : ℕ) {γ : Type*} (T : Ω₀ → γ)
    (x : Fin c → γ) :
    (P₀.pi c).prob (fun ω i => T (ω i)) x = ∏ i, P₀.prob T (x i) := by
  unfold FinProb.prob
  have h1 : ∀ ω : Fin c → Ω₀, (if (fun i => T (ω i)) = x then (P₀.pi c).p ω else 0) =
      ∏ i, (if T (ω i) = x i then P₀.p (ω i) else 0) := by
    intro ω
    by_cases h : (fun i => T (ω i)) = x
    · have hi : ∀ i, T (ω i) = x i := fun i => congrFun h i
      rw [if_pos h, FinProb.pi_p]
      exact Finset.prod_congr rfl (fun i _ => (if_pos (hi i)).symm)
    · obtain ⟨i, hi⟩ : ∃ i, T (ω i) ≠ x i := by
        by_contra hne
        push_neg at hne
        exact h (funext hne)
      rw [if_neg h]
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset Ω₀)
    (fun (i : Fin c) (a : Ω₀) => if T a = x i then P₀.p a else 0)
  rw [Fintype.piFinset_univ] at h2
  exact (Finset.sum_congr rfl (fun ω _ => by convert h1 ω)).trans h2

/-- **`H(Y | T) = c ∑_τ ν(τ) log |τ|`** (`= c w 𝔼 r(T)`). -/
theorem condEnt_Y_eq (ν : TypeDist Zs k u) (c : ℕ) :
    ((P0 ν).pi c).condEnt (Yvec (c := c) (ν := ν)) (tvec (c := c) (ν := ν)) =
      c * ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) := by
  have hcard0 : ∀ τ : TypeT Zs k u, (τ.reps.card : ℝ) ≠ 0 := fun τ => by
    exact_mod_cast τ.nonempty.card_pos.ne'
  have hinj : ∀ ω ω' : Fin c → Ω0 ν, Yvec ω = Yvec ω' → tvec ω = tvec ω' → ω = ω' := by
    intro ω ω' hy ht
    funext i
    exact Ω0_ext (congrFun ht i) (congrFun hy i)
  have key := ((P0 ν).pi c).condEnt_of_fibre (f := Yvec (c := c) (ν := ν))
    (T := tvec (c := c) (ν := ν)) hinj (fun τs => ∏ i, (τs i).reps.card) (by
      intro ω
      show ((P0 ν).pi c).p ω * ((∏ i, (T0 (ω i)).reps.card : ℕ) : ℝ) =
        ((P0 ν).pi c).prob (fun ω i => T0 (ω i)) (fun i => T0 (ω i))
      rw [prob_pi (P0 ν) c T0 (fun i => T0 (ω i)), FinProb.pi_p, Nat.cast_prod,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      show (P0 ν).p (ω i) * ((T0 (ω i)).reps.card : ℝ) = (P0 ν).prob T0 (T0 (ω i))
      rw [prob_T0 ν (ω i), P0_p]
      have hc := hcard0 (T0 (ω i))
      show ν.wt (T0 (ω i)) / ((T0 (ω i)).reps.card : ℝ) * ((T0 (ω i)).reps.card : ℝ) =
        ν.wt (T0 (ω i))
      field_simp)
  have e1 : ∀ ω : Fin c → Ω0 ν,
      Real.log ((∏ i, (T0 (ω i)).reps.card : ℕ) : ℝ) =
        ∑ i : Fin c, Real.log ((T0 (ω i)).reps.card : ℝ) := by
    intro ω
    rw [Nat.cast_prod, Real.log_prod]
    intro i _
    exact hcard0 _
  have e2 : ((P0 ν).pi c).expect (fun ω => Real.log
        (((fun τs : Fin c → TypeT Zs k u => ∏ i, (τs i).reps.card) (tvec (c := c) (ν := ν) ω) : ℕ) : ℝ)) =
      ((P0 ν).pi c).expect (fun ω => ∑ i : Fin c, Real.log ((T0 (ω i)).reps.card : ℝ)) := by
    unfold FinProb.expect
    refine Finset.sum_congr rfl (fun ω _ => ?_)
    congr 1
    exact e1 ω
  refine key.trans (e2.trans ?_)
  rw [expect_finsum ((P0 ν).pi c) Finset.univ
    (fun i ω => Real.log ((T0 (ω i)).reps.card : ℝ))]
  have e3 : ∀ i : Fin c, ((P0 ν).pi c).expect (fun ω => Real.log ((T0 (ω i)).reps.card : ℝ)) =
      ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) := by
    intro i
    refine (FinProb.expect_coord (P0 ν) c i
      (fun a => Real.log ((T0 a).reps.card : ℝ))).trans ?_
    exact expect_P0 ν (fun τ => Real.log (τ.reps.card : ℝ))
  simp only [e3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## The witness `I` -/

variable (L : LatticeFacts)

/-- A witness `I` of goodness (any choice works, `I` is transmitted). -/
def IofG (R β d₀ : ℝ) (τ : TypeT Zs k u) (J : Finset (Fin m)) : Finset (Fin k) :=
  Classical.epsilon fun I : Finset (Fin k) => (I.card : ℝ) ≤ 2 * β * k ∧
    ∀ ρ ∈ τ.reps, (dim (L.U R (τ.V I (ρ.part I) ⊓ E J)) : ℝ) ≤ d₀

lemma IofG_spec {R β d₀ : ℝ} {τ : TypeT Zs k u} {J : Finset (Fin m)}
    (h : τ.Good L R β d₀ J) :
    ((IofG L R β d₀ τ J).card : ℝ) ≤ 2 * β * k ∧
      ∀ ρ ∈ τ.reps, (dim (L.U R (τ.V (IofG L R β d₀ τ J) (ρ.part (IofG L R β d₀ τ J)) ⊓ E J)) : ℝ)
        ≤ d₀ :=
  Classical.epsilon_spec (p := fun I : Finset (Fin k) => (I.card : ℝ) ≤ 2 * β * k ∧
    ∀ ρ ∈ τ.reps, (dim (L.U R (τ.V I (ρ.part I) ⊓ E J)) : ℝ) ≤ d₀) h

lemma good_data {ν : TypeDist Zs k u} {c : ℕ} (R β d₀ : ℝ)
    (bad : TypeT Zs k u → Finset (Fin m) → Prop)
    (hbad : ∀ τ J, bad τ J ↔ ¬ τ.Good L R β d₀ J) (D : Finset (Fin m))
    (ω : Fin c → Ω0 ν) (i : Fin c) (hb : ¬ bad (T0 (ω i)) (Jset ν D i ω)) :
    ((IofG L R β d₀ (T0 (ω i)) (Jset ν D i ω)).card : ℝ) ≤ 2 * β * k ∧
      (dim (L.U R (Vp (T0 (ω i)) (msg5 bad (IofG L R β d₀) D ω i) ⊓ E (Jset ν D i ω))) : ℝ)
        ≤ d₀ := by
  have hg : (T0 (ω i)).Good L R β d₀ (Jset ν D i ω) := by
    by_contra h
    exact hb ((hbad _ _).mpr h)
  obtain ⟨h1, h2⟩ := IofG_spec L hg
  refine ⟨h1, ?_⟩
  have e5 : msg5 bad (IofG L R β d₀) D ω i = (IofG L R β d₀ (T0 (ω i)) (Jset ν D i ω),
      (R0 (ω i)).part (IofG L R β d₀ (T0 (ω i)) (Jset ν D i ω))) := by
    unfold msg5
    rw [if_neg hb]
  unfold Vp
  rw [e5]
  exact h2 (R0 (ω i)) (R0_mem (ω i))

/-! ## The bundled bound -/

/-- **The eight costs, bundled.** For `bad = ¬ Good` (any `bad` with `hbad`), `Iof = IofG`,
`Uf = U_{√R}`, `D = Dset ν (e^{-a/4}/c)` and `ρ₀ = e^{-a/8}`:
`c ∑_τ ν(τ) log|τ| = H(Y | T) ≤ M1 + … + M8`. -/
theorem bundle_bound {ν : TypeDist Zs k u} {c : ℕ} (hc : 0 < c)
    {a R β d₀ : ℝ} (ha : 0 < a) (hR : 1 < R) (hd0 : 0 ≤ d₀)
    (hZ : ∀ z ∈ Zs, l1 z ≤ u)
    (hν : ∀ J : Finset (Fin m), (J.card : ℝ) ≤ 3 * c * ((k : ℝ) * u) * Real.exp (a / 4) →
      (∑ τ ∈ ν.supp, if τ.Good L R β d₀ J then 0 else ν.wt τ) ≤ β)
    (hw1 : 1 ≤ (k : ℝ) * u) (hwm : (k : ℝ) * u ≤ m)
    (hs3 : 0 < (c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)))
    (hs3m : (c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)) ≤ m / 2)
    (hs5 : 0 < 2 * β * k * u) (hs5m : 2 * β * k * u ≤ m)
    {lam : ℝ} (hlam : 0 < lam) {s : ℝ} (hs : 0 < s)
    (hLw : ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (1 / Real.exp (-(a / 8))) * ((k : ℝ) * u) * s ^ 2)
    (bad : TypeT Zs k u → Finset (Fin m) → Prop)
    (hbad : ∀ τ J, bad τ J ↔ ¬ τ.Good L R β d₀ J) :
    (c : ℝ) * ∑ τ ∈ ν.supp, ν.wt τ * Real.log (τ.reps.card : ℝ) ≤
      Real.log (((reps Zs (k * c) u).image Rep.val).card : ℝ) + 2 * c * Real.log 2 +
      ((c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4))) *
        Real.log (Real.exp 1 * m / ((c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)))) +
      β * c * (((k : ℝ) * u) * Real.log (3 * Real.exp 1 * m / ((k : ℝ) * u))) +
      c * (k * Real.log 2 + (2 * β * k * u) * Real.log (3 * Real.exp 1 * m / (2 * β * k * u))) +
      c * (c1 * (((k : ℝ) * u) / R) * Real.log (3 * m * R / ((k : ℝ) * u))) +
      (lam * (c * (s * ((k : ℝ) * u) + Real.exp (-(a / 8)) * ((k : ℝ) * u))) +
        (c : ℝ) * ((2 * (k * u + ⌊d₀⌋₊) : ℕ) : ℝ) *
          Real.log ((1 + Real.exp (-lam)) / (1 - Real.exp (-lam)))) +
      c * (c1 * (((k : ℝ) * u) / R ^ 2) * Real.log (3 * m * R ^ 2 / ((k : ℝ) * u)) +
        d₀ * Real.log (3 * Real.sqrt m)) := by
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨Uf, hUf⟩ : ∃ Uf : Sub m → Sub m, ∀ W, Uf W = L.U (Real.sqrt R) W :=
    ⟨fun W => L.U (Real.sqrt R) W, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Finset (Fin m), D = Dset ν (Real.exp (-(a / 4)) / c) := ⟨_, rfl⟩
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℝ, ρ0 = Real.exp (-(a / 8)) := ⟨_, rfl⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hcne : (c : ℝ) ≠ 0 := hcR.ne'
  have hw0 : 0 < (k : ℝ) * u := by linarith
  have hρpos : 0 < ρ0 := by rw [hρ0]; exact Real.exp_pos _
  have hρ1 : ρ0 < 1 := by rw [hρ0]; exact Real.exp_lt_one_iff.mpr (by linarith)
  -- the permitted sets
  have hperm : ∀ (i : Fin c) (ω : Fin c → Ω0 ν),
      (fun J : Finset (Fin m) => (J.card : ℝ) ≤ 3 * c * ((k : ℝ) * u) * Real.exp (a / 4))
        (Jset ν D i ω) := by
    intro i ω
    rw [hD]
    exact card_Jset_permitted ν hc a ha.le i ω
  -- p_j ≤ θ off D
  have hpj : ∀ j, j ∉ D → pj ν j ≤ Real.exp (-(a / 4)) / c := by
    intro j hj
    by_contra hlt
    push_neg at hlt
    refine hj ?_
    rw [hD]
    simp only [Dset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hlt
  have hdel : ∀ j, j ∉ D → (c : ℝ) * pj ν j ≤ Real.exp (-(a / 8)) * ρ0 := by
    intro j hj
    have h1 := mul_le_mul_of_nonneg_left (hpj j hj) hcR.le
    have hinv : (c : ℝ) * (c : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hcne
    have h2 : (c : ℝ) * (Real.exp (-(a / 4)) / c) = Real.exp (-(a / 4)) := by
      calc (c : ℝ) * (Real.exp (-(a / 4)) / c) = ((c : ℝ) * (c : ℝ)⁻¹) * Real.exp (-(a / 4)) := by
            rw [div_eq_mul_inv]; ring
        _ = Real.exp (-(a / 4)) := by rw [hinv, one_mul]
    have h3 : Real.exp (-(a / 8)) * ρ0 = Real.exp (-(a / 4)) := by
      rw [hρ0, ← Real.exp_add]; congr 1; ring
    rw [h3]
    linarith
  -- the pivots
  have hpiv : ∀ (ω : Fin c → Ω0 ν) (i : Fin c), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (Pivot.pivots (Usp bad (IofG L R β d₀) Uf D ω i) D).card ≤ 2 * (k * u + ⌊d₀⌋₊) := by
    intro ω i hb
    obtain ⟨_, hdim⟩ := good_data L R β d₀ bad hbad D ω i hb
    have h1 := Pivot.card_pivots_le (Usp bad (IofG L R β d₀) Uf D ω i) D
    have hw : ((Kset ν D ω \ Jset ν D i ω).card) ≤ k * u := by
      exact_mod_cast card_Kset_sdiff_le ν D i ω
    have hd : dim (L.U R (Vp (T0 (ω i)) (msg5 bad (IofG L R β d₀) D ω i) ⊓ E (Jset ν D i ω))) ≤
        ⌊d₀⌋₊ := Nat.le_floor hdim
    have h2 := rank_coord_ext_c L hR (Vp (T0 (ω i)) (msg5 bad (IofG L R β d₀) D ω i))
      (Jset_subset_Kset ν D i ω) hw hd
    have h3 : dim (Usp bad (IofG L R β d₀) Uf D ω i) ≤ 2 * (k * u + ⌊d₀⌋₊) := by
      unfold Usp
      rw [hUf]
      exact h2
    exact h1.trans h3
  have hI : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), (T0 (ω i)).Good L R β d₀ (Jset ν D i ω) →
      ((IofG L R β d₀ (T0 (ω i)) (Jset ν D i ω)).card : ℝ) ≤ 2 * β * k := by
    intro i ω hg
    exact (IofG_spec L hg).1
  have hdim8 : ∀ (i : Fin c) (ω : Fin c → Ω0 ν), ¬ bad (T0 (ω i)) (Jset ν D i ω) →
      (dim (L.U R (Vp (T0 (ω i)) (msg5 bad (IofG L R β d₀) D ω i) ⊓ E (Jset ν D i ω))) : ℝ)
        ≤ d₀ := fun i ω hb => (good_data L R β d₀ bad hbad D ω i hb).2
  -- the costs
  have hY := condEnt_Y_eq ν c
  have hchain := condEnt_Y_le_chain (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
  have c1' := cost1 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
  have c2' := cost2 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
  have c3' := cost3 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
    (θ := Real.exp (-(a / 4)) / c) (s := (c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)))
    (div_nonneg (Real.exp_pos _).le hcR.le) hpj
    (by
      have hinv : (c : ℝ) * (c : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hcne
      have e : (c : ℝ) ^ 2 * (Real.exp (-(a / 4)) / c) * ((k : ℝ) * u) =
          (c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)) := by
        calc (c : ℝ) ^ 2 * (Real.exp (-(a / 4)) / c) * ((k : ℝ) * u)
            = ((c : ℝ) * (c : ℝ)⁻¹) * ((c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4))) := by
              rw [div_eq_mul_inv]; ring
          _ = (c : ℝ) * ((k : ℝ) * u) * Real.exp (-(a / 4)) := by rw [hinv, one_mul]
      exact e.le)
    hs3 hs3m
  have c4' := cost4 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
    (fun τ J => τ.Good L R β d₀ J) hbad hw0 hwm β
    (fun J : Finset (Fin m) => (J.card : ℝ) ≤ 3 * c * ((k : ℝ) * u) * Real.exp (a / 4))
    hperm hν
  have c5' := cost5 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
    (fun τ J => τ.Good L R β d₀ J) hbad β hZ
    (fun i ω hg => hI i ω hg) hs5 hs5m
  have c6' := cost6 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0 L
    (Rq := Real.sqrt R) (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR.le) hUf hw1 hwm
  rw [Real.sq_sqrt hR0] at c6'
  have c7' := cost7_bound (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0
    (n := 2 * (k * u + ⌊d₀⌋₊)) hpiv hlam hρpos hρ1 hs
    (δ := Real.exp (-(a / 8))) (Real.exp_pos _).le hdel (by rw [hρ0]; exact hLw)
  have c8' := cost8 (ν := ν) (c := c) bad (IofG L R β d₀) Uf D ρ0 L (Rp := R)
    hR.le hdim8 hd0 hw1 hwm
  rw [hY] at hchain
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hchain
  linarith

end Experiment
end LocalCount.Level
