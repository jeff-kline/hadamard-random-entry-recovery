import LocalCount.Defs
import LocalCount.Adaptive.Strategy
import LocalCount.Adaptive.Combinators

/-!
# Numeric facts for the cost analysis (M3b, stage 2)

`Aux S`: extra facts about the abstract parameters of a `Setting`; `SvR`: strategies with a real
cost bound; geometric sums and the algebra of the final cost bound.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Adaptive

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Extra facts about the parameters, used only in the cost analysis. -/
structure Aux (S : Setting ι) : Prop where
  eps_pos : ∀ j, 0 < S.eps j
  q_lt : ∀ j, j < S.jstar → S.q j = 16 * S.lam / S.eps j
  q_le_div : ∀ j, j ≤ S.jstar → S.q j ≤ 16 * S.lam / S.eps j
  eps0 : S.eps 0 = 1 / 32
  eps_le : ∀ j, S.eps j ≤ 1 / 32
  eps_succ : ∀ m, S.eps m ≤ 4 * S.eps (m + 1)
  lamDelta : Real.log 2 ≤ S.lam * (S.Δ : ℝ)
  Hlow : (S.Δ : ℝ) * 2 ^ (S.H - 1) ≤ (Fintype.card ι : ℝ)

/-- Strategy identifies every word of `V` within `r` rounds and real cost `c`. -/
def SvR (V : Finset (ι → Bool)) (T : Strategy ι) (r : ℕ) (c : ℝ) : Prop :=
  ∀ x ∈ V, T.result x = x ∧ T.rounds x ≤ r ∧ (T.cost x : ℝ) ≤ c

lemma SvR.mono {V : Finset (ι → Bool)} {T : Strategy ι} {r r' : ℕ} {c c' : ℝ}
    (h : SvR V T r c) (hr : r ≤ r') (hc : c ≤ c') : SvR V T r' c' :=
  fun x hx => ⟨(h x hx).1, le_trans (h x hx).2.1 hr, le_trans (h x hx).2.2 hc⟩

lemma SvR.of_empty {V : Finset (ι → Bool)} (h : V = ∅) (T : Strategy ι) (r : ℕ) (c : ℝ) :
    SvR V T r c := by
  intro x hx
  rw [h] at hx
  simp at hx

lemma SvR.done {V : Finset (ι → Bool)} (y : ι → Bool) (h : ∀ x ∈ V, x = y) (r : ℕ) {c : ℝ}
    (hc : 0 ≤ c) : SvR V (Strategy.done y) r c := by
  intro x hx
  refine ⟨?_, ?_, ?_⟩
  · simp only [Strategy.result]; exact (h x hx).symm
  · simp [Strategy.rounds]
  · simpa [Strategy.cost] using hc

lemma SvR.ask {V : Finset (ι → Bool)} (Q : Finset ι) (T : (Q → Bool) → Strategy ι) {r : ℕ}
    {c c' : ℝ} (h : ∀ a : Q → Bool, SvR (V.filter fun x => ∀ i : Q, x i.1 = a i) (T a) r c')
    (hc : (Q.card : ℝ) + c' ≤ c) : SvR V (Strategy.ask Q T) (r + 1) c := by
  intro x hx
  have hmem : x ∈ V.filter fun x' => ∀ i : Q, x' i.1 = (fun i : Q => x i.1) i :=
    Finset.mem_filter.mpr ⟨hx, fun i => rfl⟩
  obtain ⟨h1, h2, h3⟩ := h (fun i : Q => x i.1) x hmem
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Strategy.result] using h1
  · simp only [Strategy.rounds]
    omega
  · simp only [Strategy.cost]
    push_cast
    linarith

lemma Dset_self (x : ι → Bool) : Dset x x = ∅ := by
  ext c
  simp [mem_Dset]

lemma geom_eq (S : Setting ι) (m n : ℕ) :
    ∑ u ∈ range n, S.rho (m + u) = 2 * S.rho m - 2 * S.rho (m + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h := rho_succ S (m + n)
    have e : m + (n + 1) = m + n + 1 := rfl
    rw [e, h]
    ring

lemma geom_le (S : Setting ι) (m n : ℕ) : ∑ u ∈ range n, S.rho (m + u) ≤ 2 * S.rho m := by
  rw [geom_eq]
  have := rho_nonneg S (m + n)
  linarith

lemma nat_succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

lemma tlog (S : Setting ι) (hS : Aux S) {m : ℕ} (hm : m < S.H) :
    ((S.H - m : ℕ) : ℝ) * Real.log 2 ≤ S.lam * S.rho m := by
  obtain ⟨T, hT⟩ : ∃ T, S.H = m + T + 1 := ⟨S.H - m - 1, by omega⟩
  have hTm : S.H - m = T + 1 := by omega
  rw [hTm]
  have h1 : ((T + 1 : ℕ) : ℝ) ≤ 2 ^ T := by exact_mod_cast nat_succ_le_two_pow T
  have hl := hS.lamDelta
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hHl := hS.Hlow
  have hpow : (2 : ℝ) ^ (S.H - 1) = 2 ^ T * 2 ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow] at hHl
  have h2 : (S.Δ : ℝ) * 2 ^ T ≤ (Fintype.card ι : ℝ) / 2 ^ m := by
    rw [le_div_iff₀ (by positivity)]
    have e : (S.Δ : ℝ) * 2 ^ T * 2 ^ m = (S.Δ : ℝ) * (2 ^ T * 2 ^ m) := by ring
    rw [e]
    exact hHl
  show _ ≤ S.lam * ((Fintype.card ι : ℝ) / 2 ^ m)
  calc ((T + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 ^ T * Real.log 2 :=
        mul_le_mul_of_nonneg_right h1 hl2.le
    _ ≤ 2 ^ T * (S.lam * S.Δ) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = S.lam * ((S.Δ : ℝ) * 2 ^ T) := by ring
    _ ≤ S.lam * ((Fintype.card ι : ℝ) / 2 ^ m) :=
        mul_le_mul_of_nonneg_left h2 S.lam_pos.le

lemma sq_le_pow (H : ℕ) : (H + 1) ^ 2 ≤ 8 * 2 ^ (H - 1) := by
  induction H with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      have e1 : k + 2 + 1 - 1 = k + 2 := by omega
      have e2 : k + 2 - 1 = k + 1 := by omega
      rw [e1]
      rw [e2] at ih
      have h3 : (k + 2 + 1 + 1) ^ 2 ≤ 2 * (k + 2 + 1) ^ 2 := by nlinarith
      have h4 : (2 : ℕ) ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      rw [h4]
      linarith

lemma rounds_real (S : Setting ι) (hS : Aux S) :
    (((S.H + 1) ^ 2 : ℕ) : ℝ) ≤ 16 * S.lam * (Fintype.card ι : ℝ) := by
  have h1 : (((S.H + 1) ^ 2 : ℕ) : ℝ) ≤ 8 * 2 ^ (S.H - 1) := by
    exact_mod_cast sq_le_pow S.H
  have hHl := hS.Hlow
  have hl := hS.lamDelta
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlam := S.lam_pos
  have hp : 0 ≤ (2 : ℝ) ^ (S.H - 1) := by positivity
  have hΔ : 1 ≤ 2 * (S.lam * (S.Δ : ℝ)) := by linarith
  have h2 : (2 : ℝ) ^ (S.H - 1) ≤ 2 * S.lam * (Fintype.card ι : ℝ) := by
    calc (2 : ℝ) ^ (S.H - 1) = 2 ^ (S.H - 1) * 1 := by ring
      _ ≤ 2 ^ (S.H - 1) * (2 * (S.lam * (S.Δ : ℝ))) := mul_le_mul_of_nonneg_left hΔ hp
      _ = 2 * S.lam * ((S.Δ : ℝ) * 2 ^ (S.H - 1)) := by ring
      _ ≤ 2 * S.lam * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left hHl (by linarith)
  linarith

lemma sum_q_bound (S : Setting ι) (hS : Aux S) (a : ℕ → ℝ) (ha0 : ∀ m, 0 ≤ a m)
    (hat : a 0 ≤ (Fintype.card ι : ℝ))
    (haA : ∀ m, 1 ≤ m → m ≤ S.jstar → a m ≤ S.eps (m - 1) * S.rho (m - 1) / 2) :
    ∀ n, n ≤ S.jstar → ∑ m ∈ range (n + 1), S.q m * a m
      ≤ 512 * S.lam * (Fintype.card ι : ℝ) + 64 * S.lam * ((Fintype.card ι : ℝ) - S.rho n) := by
  intro n
  induction n with
  | zero =>
    intro _
    have hq := hS.q_le_div 0 (Nat.zero_le _)
    have he0 := hS.eps0
    have hq0 := S.q_pos 0
    have hlam := S.lam_pos
    have hr0 : S.rho 0 = (Fintype.card ι : ℝ) := by simp [Setting.rho]
    rw [he0] at hq
    have hq' : S.q 0 ≤ 512 * S.lam := by
      have : 16 * S.lam / (1 / 32) = 512 * S.lam := by ring
      linarith
    rw [Finset.sum_range_one, hr0]
    have h1 : S.q 0 * a 0 ≤ 512 * S.lam * (Fintype.card ι : ℝ) :=
      mul_le_mul hq' hat (ha0 0) (by linarith)
    linarith
  | succ n ih =>
    intro hn
    rw [Finset.sum_range_succ]
    have ih' := ih (by omega)
    have hA := haA (n + 1) (by omega) hn
    simp only [Nat.add_sub_cancel] at hA
    have hq := hS.q_le_div (n + 1) hn
    have he1 := hS.eps_pos (n + 1)
    have he2 := hS.eps_succ n
    have hlam := S.lam_pos
    have hρ := rho_nonneg S n
    have hne : S.eps (n + 1) ≠ 0 := he1.ne'
    have hu : 16 * S.lam / S.eps (n + 1) * S.eps (n + 1) = 16 * S.lam := by field_simp
    have hu0 : 0 ≤ 16 * S.lam / S.eps (n + 1) := div_nonneg (by linarith) he1.le
    have hqa : S.q (n + 1) * a (n + 1) ≤ 16 * S.lam / S.eps (n + 1) * a (n + 1) :=
      mul_le_mul_of_nonneg_right hq (ha0 _)
    have hb : 16 * S.lam / S.eps (n + 1) * a (n + 1)
        ≤ 16 * S.lam / S.eps (n + 1) * (S.eps n * S.rho n / 2) :=
      mul_le_mul_of_nonneg_left hA hu0
    have hc : 16 * S.lam / S.eps (n + 1) * (S.eps n * S.rho n / 2)
        ≤ 16 * S.lam / S.eps (n + 1) * (4 * S.eps (n + 1) * S.rho n / 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hu0
      have := mul_le_mul_of_nonneg_right he2 hρ
      linarith
    have hd : 16 * S.lam / S.eps (n + 1) * (4 * S.eps (n + 1) * S.rho n / 2)
        = 32 * S.lam * S.rho n := by
      calc 16 * S.lam / S.eps (n + 1) * (4 * S.eps (n + 1) * S.rho n / 2)
          = (16 * S.lam / S.eps (n + 1) * S.eps (n + 1)) * (2 * S.rho n) := by ring
        _ = 32 * S.lam * S.rho n := by rw [hu]; ring
    have hr : S.rho (n + 1) = S.rho n / 2 := rho_succ S n
    rw [hr]
    nlinarith

end LocalCount.Adaptive
