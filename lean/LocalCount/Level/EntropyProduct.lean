import LocalCount.Level.Entropy

/-!
# Product spaces and independence (plan item E1)

`FinProb.pi P₀ c` is the product of `c` independent copies of `P₀` on `Fin c → Ω₀`.
`expect_pi_indep`: if `G` does not depend on coordinate `i`, then
`𝔼[F(ω_i) G(ω)] = 𝔼₀[F] · 𝔼[G]`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Entropy
namespace FinProb

variable {Ω₀ : Type*} [Fintype Ω₀]

/-- The product of `c` independent copies of `P₀`. -/
def pi (P₀ : FinProb Ω₀) (c : ℕ) : FinProb (Fin c → Ω₀) where
  p ω := ∏ i, P₀.p (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => P₀.nonneg _
  sum_one := by
    calc ∑ ω : Fin c → Ω₀, ∏ i, P₀.p (ω i)
        = ∑ ω ∈ Fintype.piFinset (fun _ : Fin c => (Finset.univ : Finset Ω₀)),
            ∏ i, P₀.p (ω i) := by rw [Fintype.piFinset_univ]
      _ = ∏ _i : Fin c, ∑ a : Ω₀, P₀.p a :=
          Finset.sum_prod_piFinset (Finset.univ : Finset Ω₀) (fun _ a => P₀.p a)
      _ = 1 := by simp [P₀.sum_one]

lemma pi_p (P₀ : FinProb Ω₀) (c : ℕ) (ω : Fin c → Ω₀) : (P₀.pi c).p ω = ∏ i, P₀.p (ω i) := rfl

/-- Symmetrisation over one coordinate. -/
lemma sum_update_symm {c : ℕ} (i : Fin c) (u : Ω₀ → ℝ) (H : (Fin c → Ω₀) → ℝ)
    (hH : ∀ ω a, H (Function.update ω i a) = H ω) :
    (∑ a, u a) * (∑ ω, H ω) = Fintype.card Ω₀ * ∑ ω, u (ω i) * H ω := by
  let e : (Fin c → Ω₀) × Ω₀ → (Fin c → Ω₀) × Ω₀ := fun x => (Function.update x.1 i x.2, x.1 i)
  have he : Function.Involutive e := by
    rintro ⟨ω, a⟩
    simp [e]
  have h1 : (∑ a, u a) * (∑ ω, H ω) =
      ∑ x : (Fin c → Ω₀) × Ω₀, u x.2 * H (Function.update x.1 i x.2) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ω _ => Finset.sum_congr rfl fun a _ => ?_
    rw [hH]
  have h2 : ∑ x : (Fin c → Ω₀) × Ω₀, u x.2 * H (Function.update x.1 i x.2) =
      ∑ x : (Fin c → Ω₀) × Ω₀, u (x.1 i) * H x.1 := by
    refine Fintype.sum_equiv (Function.Involutive.toPerm e he) _ _ fun x => ?_
    simp [Function.Involutive.coe_toPerm, e]
  rw [h1, h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.mul_sum]

theorem expect_pi_indep (P₀ : FinProb Ω₀) (c : ℕ) (i : Fin c) (F : Ω₀ → ℝ)
    (G : (Fin c → Ω₀) → ℝ) (hG : ∀ ω a, G (Function.update ω i a) = G ω) :
    (P₀.pi c).expect (fun ω => F (ω i) * G ω) = P₀.expect F * (P₀.pi c).expect G := by
  let R : (Fin c → Ω₀) → ℝ := fun ω => ∏ j ∈ Finset.univ.erase i, P₀.p (ω j)
  have hR : ∀ ω a, R (Function.update ω i a) = R ω := by
    intro ω a
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  let H : (Fin c → Ω₀) → ℝ := fun ω => R ω * G ω
  have hH : ∀ ω a, H (Function.update ω i a) = H ω := by
    intro ω a
    simp only [H, hR, hG]
  have hp : ∀ ω, (P₀.pi c).p ω = P₀.p (ω i) * R ω := fun ω =>
    (Finset.mul_prod_erase Finset.univ (fun j => P₀.p (ω j)) (Finset.mem_univ i)).symm
  have hcard : (Fintype.card Ω₀ : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Ω₀ := by
      rw [Fintype.card_pos_iff]
      by_contra hne
      rw [not_nonempty_iff] at hne
      have := P₀.sum_one
      simp at this
    exact_mod_cast this.ne'
  have h1 := sum_update_symm i (fun a => P₀.p a * F a) H hH
  have h2 := sum_update_symm i (fun a => P₀.p a) H hH
  have e1 : (P₀.pi c).expect (fun ω => F (ω i) * G ω) = ∑ ω, P₀.p (ω i) * F (ω i) * H ω := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hp]
    simp only [H]
    ring
  have e2 : (P₀.pi c).expect G = ∑ ω, P₀.p (ω i) * H ω := by
    unfold expect
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hp]
    simp only [H]
    ring
  rw [e1, e2]
  have h3 : ∑ a, P₀.p a = 1 := P₀.sum_one
  simp only [h3, one_mul] at h2
  have h1' : (∑ a, P₀.p a * F a) * (∑ ω, H ω) =
      Fintype.card Ω₀ * ∑ ω, P₀.p (ω i) * F (ω i) * H ω := h1
  have hE : P₀.expect F = ∑ a, P₀.p a * F a := rfl
  have : (Fintype.card Ω₀ : ℝ) * ∑ ω, P₀.p (ω i) * F (ω i) * H ω =
      (Fintype.card Ω₀ : ℝ) * (P₀.expect F * ∑ ω, P₀.p (ω i) * H ω) := by
    calc (Fintype.card Ω₀ : ℝ) * ∑ ω, P₀.p (ω i) * F (ω i) * H ω
        = (∑ a, P₀.p a * F a) * (∑ ω, H ω) := h1'.symm
      _ = (∑ a, P₀.p a * F a) * ((Fintype.card Ω₀ : ℝ) * ∑ ω, P₀.p (ω i) * H ω) := by
          rw [← h2]
      _ = (Fintype.card Ω₀ : ℝ) * (P₀.expect F * ∑ ω, P₀.p (ω i) * H ω) := by
          rw [hE]; ring
  exact mul_left_cancel₀ hcard this

end FinProb

end Entropy
end LocalCount.Level
