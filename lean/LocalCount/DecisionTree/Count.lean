import LocalCount.DecisionTree.Distance

/-!
# Lemma 7.4, second claim: local counting for decision trees

The paper's induction on `t` passes to restrictions to `m' - 1` variables. Here the restriction
`g_b = g ∘ (update · i b)` is kept as a function on the full cube `Fin m → Bool`, and distances stay
normalised by `2^m`. The identity `2 d(F, g) = d(F_0, g_0) + d(F_1, g_1)` replaces
`μ(F, g) = (μ_0 + μ_1) / 2`. The bound `A_t = 2 (6m)^t` keeps the original `m`.
-/

open Finset

noncomputable section

namespace LocalCount.DecisionTree

variable {m : ℕ}

/-! ### Restriction of trees -/

/-- Substitute `x i = b` in a tree. -/
def DTree.sub (i : Fin m) (b : Bool) : DTree m → DTree m
  | .leaf c => .leaf c
  | .node j lo hi =>
    if j = i then (if b then hi.sub i b else lo.sub i b) else .node j (lo.sub i b) (hi.sub i b)

theorem eval_sub (i : Fin m) (b : Bool) (T : DTree m) (x : Fin m → Bool) :
    (T.sub i b).eval x = T.eval (Function.update x i b) := by
  induction T with
  | leaf c => simp [DTree.sub, DTree.eval]
  | node j lo hi ihl ihh =>
    by_cases hj : j = i
    · subst hj
      cases b <;> simp [DTree.sub, DTree.eval, ihl, ihh]
    · simp [DTree.sub, DTree.eval, hj, ihl, ihh, Function.update_apply]

theorem depth_sub (i : Fin m) (b : Bool) (T : DTree m) : (T.sub i b).depth ≤ T.depth := by
  induction T with
  | leaf c => simp [DTree.sub, DTree.depth]
  | node j lo hi ihl ihh =>
    by_cases hj : j = i
    · cases b <;> simp [DTree.sub, DTree.depth, hj] <;> omega
    · simp [DTree.sub, DTree.depth, hj]
      omega

theorem DT_zero {g : (Fin m → Bool) → Bool} (hg : g ∈ DT m 0) :
    g = (fun _ => false) ∨ g = (fun _ => true) := by
  obtain ⟨T, hT, rfl⟩ := mem_DT.1 hg
  cases T with
  | leaf c =>
    cases c
    · left; funext x; simp [DTree.eval]
    · right; funext x; simp [DTree.eval]
  | node i lo hi => exact absurd hT (by simp [DTree.depth])

theorem DT_split {s : ℕ} {g : (Fin m → Bool) → Bool} (hg : g ∈ DT m (s + 1)) :
    g = (fun _ => false) ∨ g = (fun _ => true) ∨
      ∃ i : Fin m, (fun x => g (Function.update x i false)) ∈ DT m s ∧
        (fun x => g (Function.update x i true)) ∈ DT m s := by
  obtain ⟨T, hT, rfl⟩ := mem_DT.1 hg
  cases T with
  | leaf c =>
    cases c
    · left; funext x; simp [DTree.eval]
    · right; left; funext x; simp [DTree.eval]
  | node i lo hi =>
    right; right
    have hd : lo.depth ≤ s ∧ hi.depth ≤ s := by
      simp only [DTree.depth] at hT
      omega
    refine ⟨i, mem_DT.2 ⟨lo.sub i false, ?_, ?_⟩, mem_DT.2 ⟨hi.sub i true, ?_, ?_⟩⟩
    · exact le_trans (depth_sub i false lo) hd.1
    · funext x
      rw [eval_sub]
      simp [DTree.eval]
    · exact le_trans (depth_sub i true hi) hd.2
    · funext x
      rw [eval_sub]
      simp [DTree.eval]

theorem ham_split (i : Fin m) (F g : (Fin m → Bool) → Bool) :
    2 * hammingDist F g =
      hammingDist (fun x => F (Function.update x i false)) (fun x => g (Function.update x i false)) +
      hammingDist (fun x => F (Function.update x i true)) (fun x => g (Function.update x i true)) := by
  simp only [ham_eq_wt]
  exact wt_split i (fun x => Bool.xor (F x) (g x))

/-! ### Counting -/

/-- Members `g` of `DT_s(m)` with `μ(F, g) < (k+1) 2^{-s-1}`, as an integer inequality. -/
def N (m s : ℕ) (F : (Fin m → Bool) → Bool) (k : ℕ) : Finset ((Fin m → Bool) → Bool) :=
  (DT m s).filter (fun g => 2 ^ (s + 1) * hammingDist F g < (k + 1) * 2 ^ m)

theorem count_k0 (t : ℕ) (F : (Fin m → Bool) → Bool) : (N m t F 0).card ≤ 1 := by
  unfold N
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  by_contra hab
  have h := dt_dist_aux ha.1 hb.1 hab
  have tri := hammingDist_triangle a F b
  rw [hammingDist_comm a F] at tri
  have h3 : 2 ^ t * hammingDist a b ≤ 2 ^ t * (hammingDist F a + hammingDist F b) :=
    Nat.mul_le_mul_left _ tri
  have h4 := ha.2
  have h5 := hb.2
  rw [pow_succ] at h4 h5
  nlinarith

def PP (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun q => q.1 + q.2 ≤ k)

theorem card_PP (k : ℕ) : (PP k).card ≤ (k + 1) ^ 2 := by
  unfold PP
  calc _ ≤ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).card := Finset.card_filter_le _ _
    _ = (k + 1) ^ 2 := by rw [Finset.card_product, Finset.card_range]; ring

/-- Glue two restrictions along variable `i`. -/
def Phi (i : Fin m) (r : ((Fin m → Bool) → Bool) × ((Fin m → Bool) → Bool)) :
    (Fin m → Bool) → Bool :=
  fun x => if x i = true then r.2 x else r.1 x

def Big (m s k : ℕ) (F : (Fin m → Bool) → Bool) : Finset ((Fin m → Bool) → Bool) :=
  ({fun _ => false, fun _ => true} : Finset ((Fin m → Bool) → Bool)) ∪
    Finset.univ.biUnion (fun i : Fin m => (PP k).biUnion (fun q =>
      (N m s (fun x => F (Function.update x i false)) q.1 ×ˢ
        N m s (fun x => F (Function.update x i true)) q.2).image (Phi i)))

theorem card_Big (s k A : ℕ) (hA : 0 < A)
    (ih : ∀ (F : (Fin m → Bool) → Bool) (k : ℕ), (N m s F k).card ≤ A ^ k)
    (F : (Fin m → Bool) → Bool) :
    (Big m s k F).card ≤ 2 + m * ((k + 1) ^ 2 * A ^ k) := by
  unfold Big
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two ?_)
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => (k + 1) ^ 2 * A ^ k) ?_).trans ?_)
  · intro i _
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => A ^ k) ?_).trans ?_)
    · intro q hq
      have hq' : q.1 + q.2 ≤ k := by
        unfold PP at hq
        exact (Finset.mem_filter.1 hq).2
      calc _ ≤ (N m s (fun x => F (Function.update x i false)) q.1 ×ˢ
              N m s (fun x => F (Function.update x i true)) q.2).card := Finset.card_image_le
        _ = (N m s (fun x => F (Function.update x i false)) q.1).card *
              (N m s (fun x => F (Function.update x i true)) q.2).card := Finset.card_product _ _
        _ ≤ A ^ q.1 * A ^ q.2 := Nat.mul_le_mul (ih _ _) (ih _ _)
        _ = A ^ (q.1 + q.2) := (pow_add _ _ _).symm
        _ ≤ A ^ k := Nat.pow_le_pow_right hA hq'
    · rw [Finset.sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_PP k)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]


theorem key_arith {k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) : 2 + m * (k + 1) ^ 2 ≤ (6 * m) ^ k := by
  have h6 : (k + 1) ^ 2 + 2 ≤ 6 ^ k := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have : 6 ^ (n + 1) = 6 * 6 ^ n := by ring
      rw [this]
      nlinarith [ih, Nat.zero_le n]
  have hmk : m ≤ m ^ k := Nat.le_self_pow (by omega) m
  calc 2 + m * (k + 1) ^ 2 ≤ m * ((k + 1) ^ 2 + 2) := by nlinarith
    _ ≤ m * 6 ^ k := Nat.mul_le_mul_left _ h6
    _ ≤ m ^ k * 6 ^ k := Nat.mul_le_mul_right _ hmk
    _ = (6 * m) ^ k := by rw [mul_pow]; ring

theorem count_nat (hm : 1 ≤ m) :
    ∀ (t : ℕ) (F : (Fin m → Bool) → Bool) (k : ℕ), (N m t F k).card ≤ (2 * (6 * m) ^ t) ^ k := by
  intro t
  induction t with
  | zero =>
    intro F k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (count_k0 0 F).trans (by simp)
    · have hsub : N m 0 F k ⊆ ({fun _ => false, fun _ => true} : Finset ((Fin m → Bool) → Bool)) := by
        intro g hg
        unfold N at hg
        rcases DT_zero (Finset.mem_filter.1 hg).1 with h | h
        · simp [h]
        · simp [h]
      calc (N m 0 F k).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
        _ ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        _ = (2 * (6 * m) ^ 0) ^ k := by simp
  | succ s ih =>
    intro F k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact (count_k0 (s + 1) F).trans (by simp)
    · have hm' : 0 < m := hm
      obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 * (6 * m) ^ s := ⟨_, rfl⟩
      have ih' : ∀ (F : (Fin m → Bool) → Bool) (k : ℕ), (N m s F k).card ≤ A ^ k := by
        intro F k; rw [hA]; exact ih F k
      have hApos : 0 < A := by rw [hA]; positivity
      have hsub : N m (s + 1) F k ⊆ Big m s k F := by
        intro g hg
        unfold N at hg
        rw [Finset.mem_filter] at hg
        obtain ⟨hgDT, hgd⟩ := hg
        unfold Big
        rcases DT_split hgDT with h | h | ⟨i, h0, h1⟩
        · apply Finset.mem_union_left; simp [h]
        · apply Finset.mem_union_left; simp [h]
        · apply Finset.mem_union_right
          rw [Finset.mem_biUnion]
          refine ⟨i, Finset.mem_univ i, ?_⟩
          rw [Finset.mem_biUnion]
          have hs := ham_split i F g
          obtain ⟨d0, hd0⟩ : ∃ d0, hammingDist (fun x => F (Function.update x i false))
              (fun x => g (Function.update x i false)) = d0 := ⟨_, rfl⟩
          obtain ⟨d1, hd1⟩ : ∃ d1, hammingDist (fun x => F (Function.update x i true))
              (fun x => g (Function.update x i true)) = d1 := ⟨_, rfl⟩
          rw [hd0, hd1] at hs
          have hM : 0 < 2 ^ m := by positivity
          have a0 := Nat.div_add_mod (2 ^ (s + 1) * d0) (2 ^ m)
          have b0 := Nat.mod_lt (2 ^ (s + 1) * d0) hM
          have a1 := Nat.div_add_mod (2 ^ (s + 1) * d1) (2 ^ m)
          have b1 := Nat.mod_lt (2 ^ (s + 1) * d1) hM
          have hk01 : 2 ^ (s + 1) * d0 / 2 ^ m + 2 ^ (s + 1) * d1 / 2 ^ m ≤ k := by
            have e : 2 ^ (s + 1 + 1) * hammingDist F g = 2 ^ (s + 1) * (d0 + d1) := by
              rw [← hs]; ring
            have c0 := Nat.div_mul_le_self (2 ^ (s + 1) * d0) (2 ^ m)
            have c1 := Nat.div_mul_le_self (2 ^ (s + 1) * d1) (2 ^ m)
            have hlt : (2 ^ (s + 1) * d0 / 2 ^ m + 2 ^ (s + 1) * d1 / 2 ^ m) * 2 ^ m
                < (k + 1) * 2 ^ m := by nlinarith [c0, c1, e, hgd]
            have := Nat.lt_of_mul_lt_mul_right hlt
            omega
          refine ⟨(2 ^ (s + 1) * d0 / 2 ^ m, 2 ^ (s + 1) * d1 / 2 ^ m), ?_, ?_⟩
          · unfold PP
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            exact ⟨⟨Nat.lt_succ_of_le (le_trans (Nat.le_add_right _ _) hk01),
              Nat.lt_succ_of_le (le_trans (Nat.le_add_left _ _) hk01)⟩, hk01⟩
          · rw [Finset.mem_image]
            refine ⟨(fun x => g (Function.update x i false), fun x => g (Function.update x i true)),
              ?_, ?_⟩
            · rw [Finset.mem_product]
              refine ⟨?_, ?_⟩
              · unfold N
                rw [Finset.mem_filter]
                refine ⟨h0, ?_⟩
                dsimp only
                rw [hd0]
                nlinarith [a0, b0]
              · unfold N
                rw [Finset.mem_filter]
                refine ⟨h1, ?_⟩
                dsimp only
                rw [hd1]
                nlinarith [a1, b1]
            · funext x
              show (if x i = true then g (Function.update x i true) else
                g (Function.update x i false)) = g x
              exact (eval_split g i x).symm
      calc (N m (s + 1) F k).card ≤ (Big m s k F).card := Finset.card_le_card hsub
        _ ≤ 2 + m * ((k + 1) ^ 2 * A ^ k) := card_Big s k A hApos ih' F
        _ ≤ (2 * (6 * m) ^ (s + 1)) ^ k := by
          have e : 2 * (6 * m) ^ (s + 1) = (6 * m) * A := by rw [hA]; ring
          rw [e, mul_pow]
          have hkey := key_arith hm hk
          have hA1 : 1 ≤ A ^ k := Nat.one_le_pow _ _ hApos
          have h2 : 2 ≤ 2 * A ^ k := by omega
          calc 2 + m * ((k + 1) ^ 2 * A ^ k) ≤ 2 * A ^ k + m * ((k + 1) ^ 2 * A ^ k) :=
                Nat.add_le_add_right h2 _
            _ = (2 + m * (k + 1) ^ 2) * A ^ k := by ring
            _ ≤ (6 * m) ^ k * A ^ k := Nat.mul_le_mul_right _ hkey

/-- **Lemma 7.4, second claim** (proof). -/
theorem dt_count_aux (hm : 1 ≤ m) (t k : ℕ) (F : (Fin m → Bool) → Bool) :
    (((DT m t).filter (fun g => (hammingDist F g : ℝ) < (k + 1) * 2 ^ m / 2 ^ (t + 1))).card : ℝ)
      ≤ (2 * (6 * (m : ℝ)) ^ t) ^ k := by
  have h := count_nat hm t F k
  have key : ∀ d : ℕ, ((d : ℝ) < ((k : ℝ) + 1) * 2 ^ m / 2 ^ (t + 1)) ↔
      2 ^ (t + 1) * d < (k + 1) * 2 ^ m := by
    intro d
    rw [lt_div_iff₀ (by positivity)]
    constructor
    · intro h1
      have : ((2 ^ (t + 1) * d : ℕ) : ℝ) < (((k + 1) * 2 ^ m : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    · intro h1
      have := (Nat.cast_lt (α := ℝ)).2 h1
      push_cast at this
      linarith
  have e : (DT m t).filter (fun g => (hammingDist F g : ℝ) < (k + 1) * 2 ^ m / 2 ^ (t + 1)) =
      N m t F k := by
    ext g
    simp only [N, Finset.mem_filter]
    exact and_congr_right (fun _ => key _)
  rw [e]
  exact_mod_cast h

end LocalCount.DecisionTree
