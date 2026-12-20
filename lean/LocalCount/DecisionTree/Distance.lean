import LocalCount.DecisionTree.Defs
import Mathlib

/-!
# Lemma 7.4, first claim: distinct decision trees of depth `t` differ in `2^(m-t)` points

Proof without polynomials over `F_2`. `E m t h` says that `h` is an XOR of indicators of "subcubes
of codimension at most `t`" (a list of at most `t` constraints `x i = b`). Trees of depth `t` are in
`E m t` (sum over leaves). A Reed-Muller induction (split on one variable) shows every nonzero member
of `E m t` has at least `2^(m-t)` ones.
-/

open Finset

noncomputable section

namespace LocalCount.DecisionTree

variable {m : ℕ}

theorem mem_DT {t : ℕ} {f : (Fin m → Bool) → Bool} :
    f ∈ DT m t ↔ ∃ T : DTree m, T.depth ≤ t ∧ T.eval = f := by
  simp [DT]

theorem card_cube : Fintype.card (Fin m → Bool) = 2 ^ m := by simp

theorem upd_eq (x : Fin m → Bool) (i : Fin m) (b : Bool) (h : x i = b) :
    Function.update x i b = x := by
  subst h
  exact Function.update_eq_self i x

theorem eval_split (h : (Fin m → Bool) → Bool) (i : Fin m) (x : Fin m → Bool) :
    h x = (if x i = true then h (Function.update x i true) else h (Function.update x i false)) := by
  cases hxi : x i
  · simp [upd_eq x i false hxi]
  · simp [upd_eq x i true hxi]

/-! ### Weights -/

/-- Number of ones of a truth table. -/
def wt (h : (Fin m → Bool) → Bool) : ℕ := ∑ x : Fin m → Bool, if h x = true then 1 else 0

theorem wt_true : wt (fun _ : Fin m → Bool => true) = 2 ^ m := by
  unfold wt
  simp [card_cube]

theorem wt_false : wt (fun _ : Fin m → Bool => false) = 0 := by
  unfold wt
  simp

theorem wt_const_le (t : ℕ) : 2 ^ m ≤ 2 ^ t * wt (fun _ : Fin m → Bool => true) := by
  rw [wt_true]
  calc 2 ^ m = 1 * 2 ^ m := (one_mul _).symm
    _ ≤ 2 ^ t * 2 ^ m := Nat.mul_le_mul_right _ Nat.one_le_two_pow

/-- Flip coordinate `i`. -/
def flp (i : Fin m) (x : Fin m → Bool) : Fin m → Bool := Function.update x i (!x i)

theorem flp_flp (i : Fin m) (x : Fin m → Bool) : flp i (flp i x) = x := by
  funext j
  by_cases hj : j = i <;> simp [flp, Function.update_apply, hj]

theorem wt_split (i : Fin m) (h : (Fin m → Bool) → Bool) :
    2 * wt h = wt (fun x => h (Function.update x i false)) +
      wt (fun x => h (Function.update x i true)) := by
  have key : ∑ x : Fin m → Bool, (if h (flp i x) = true then 1 else 0) = wt h :=
    Fintype.sum_equiv (Function.Involutive.toPerm (flp i) (flp_flp i)) _ _ (fun x => rfl)
  have pt : ∀ x : Fin m → Bool,
      ((if h x = true then 1 else 0) + (if h (flp i x) = true then 1 else 0) : ℕ) =
      (if h (Function.update x i false) = true then 1 else 0) +
        (if h (Function.update x i true) = true then 1 else 0) := by
    intro x
    cases hxi : x i
    · have a : Function.update x i false = x := upd_eq x i false hxi
      have b : Function.update x i true = flp i x := by simp [flp, hxi]
      rw [a, b]
    · have a : Function.update x i true = x := upd_eq x i true hxi
      have b : Function.update x i false = flp i x := by simp [flp, hxi]
      rw [a, b, Nat.add_comm]
  calc 2 * wt h = wt h + wt h := two_mul _
    _ = ∑ x : Fin m → Bool, ((if h x = true then 1 else 0) + (if h (flp i x) = true then 1 else 0)) := by
        rw [Finset.sum_add_distrib, key]
        try rfl
    _ = ∑ x : Fin m → Bool, ((if h (Function.update x i false) = true then 1 else 0) +
          (if h (Function.update x i true) = true then 1 else 0)) :=
        Finset.sum_congr rfl (fun x _ => pt x)
    _ = _ := by
        rw [Finset.sum_add_distrib]
        try rfl

theorem ham_eq_wt (f g : (Fin m → Bool) → Bool) :
    hammingDist f g = wt (fun x => Bool.xor (f x) (g x)) := by
  unfold wt hammingDist
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases hf : f x <;> cases hg : g x <;> simp [hf, hg]

theorem xor_eq_false_iff (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> simp

theorem xor4 (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-! ### The class `E` -/

/-- Indicator of the set of points satisfying the constraints `x i = b`, `(i, b) ∈ L`. -/
def ic (L : List (Fin m × Bool)) (x : Fin m → Bool) : Bool := decide (∀ p ∈ L, x p.1 = p.2)

/-- XORs of indicators of subcubes of codimension at most `t`. -/
inductive E (m : ℕ) : ℕ → ((Fin m → Bool) → Bool) → Prop
  | zero (t : ℕ) : E m t (fun _ => false)
  | ind (t : ℕ) (L : List (Fin m × Bool)) (hL : L.length ≤ t) : E m t (ic L)
  | add (t : ℕ) (a b : (Fin m → Bool) → Bool) :
      E m t a → E m t b → E m t (fun x => Bool.xor (a x) (b x))

theorem E_mono {s : ℕ} {h : (Fin m → Bool) → Bool} (hE : E m s h) :
    ∀ t, s ≤ t → E m t h := by
  induction hE with
  | zero => intro t _; exact E.zero t
  | ind L hL => intro t hst; exact E.ind t L (le_trans hL hst)
  | add a b' _ _ iha ihb => intro t hst; exact E.add t a b' (iha t hst) (ihb t hst)

theorem ic_upd (L : List (Fin m × Bool)) (i : Fin m) (b : Bool)
    (hc : ∀ p ∈ L, p.1 = i → p.2 = b) (x : Fin m → Bool) :
    ic L (Function.update x i b) = ic (L.filter fun p => decide (p.1 ≠ i)) x := by
  unfold ic
  rw [decide_eq_decide]
  constructor
  · intro h p hp
    rw [List.mem_filter] at hp
    have hne : p.1 ≠ i := by simpa using hp.2
    have := h p hp.1
    simpa [Function.update_apply, hne] using this
  · intro h p hp
    by_cases hpi : p.1 = i
    · have := hc p hp hpi
      simp [Function.update_apply, hpi, this]
    · have := h p (List.mem_filter.2 ⟨hp, by simpa using hpi⟩)
      simpa [Function.update_apply, hpi] using this

theorem ic_upd_false (L : List (Fin m × Bool)) (i : Fin m) (b : Bool)
    (hc : ¬ ∀ p ∈ L, p.1 = i → p.2 = b) (x : Fin m → Bool) :
    ic L (Function.update x i b) = false := by
  unfold ic
  rw [decide_eq_false_iff_not]
  intro h
  apply hc
  intro p hp hpi
  have h2 := h p hp
  simp [Function.update_apply, hpi] at h2
  first | exact h2 | exact h2.symm

theorem filter_len_lt (L : List (Fin m × Bool)) (i : Fin m) (b : Bool)
    (h : ¬ ∀ p ∈ L, p.1 = i → p.2 = b) :
    (L.filter fun p => decide (p.1 ≠ i)).length < L.length := by
  push_neg at h
  obtain ⟨p, hp, hpi, _⟩ := h
  refine Nat.lt_of_le_of_ne (List.length_filter_le _ _) (fun heq => ?_)
  have e : L.filter (fun p => decide (p.1 ≠ i)) = L :=
    (List.filter_sublist (l := L)).eq_of_length heq
  have hmem : p ∈ L.filter (fun p => decide (p.1 ≠ i)) := by rw [e]; exact hp
  rw [List.mem_filter] at hmem
  simp [hpi] at hmem

theorem E_asg (i : Fin m) (b : Bool) {t : ℕ} {h : (Fin m → Bool) → Bool} (hE : E m t h) :
    E m t (fun x => h (Function.update x i b)) := by
  induction hE with
  | zero => exact E.zero t
  | ind L hL =>
    by_cases hc : ∀ p ∈ L, p.1 = i → p.2 = b
    · have e : (fun x => ic L (Function.update x i b)) = ic (L.filter fun p => decide (p.1 ≠ i)) :=
        funext (ic_upd L i b hc)
      rw [e]
      exact E.ind t _ (le_trans (List.length_filter_le _ _) hL)
    · have e : (fun x => ic L (Function.update x i b)) = fun _ => false :=
        funext (ic_upd_false L i b hc)
      rw [e]
      exact E.zero t
  | add a b' _ _ iha ihb => exact E.add t _ _ iha ihb

theorem E_der (i : Fin m) {t : ℕ} {h : (Fin m → Bool) → Bool} (hE : E m t h) :
    ∀ s, t = s + 1 →
      E m s (fun x => Bool.xor (h (Function.update x i false)) (h (Function.update x i true))) := by
  induction hE with
  | zero =>
    intro s _
    exact E.zero s
  | ind L hL =>
    intro s ht
    subst ht
    by_cases h0 : ∀ p ∈ L, p.1 = i → p.2 = false
    · by_cases h1 : ∀ p ∈ L, p.1 = i → p.2 = true
      · have e : (fun x => Bool.xor (ic L (Function.update x i false)) (ic L (Function.update x i true)))
            = fun _ => false := by
          funext x
          rw [ic_upd L i false h0, ic_upd L i true h1]
          simp
        rw [e]
        exact E.zero s
      · have e : (fun x => Bool.xor (ic L (Function.update x i false)) (ic L (Function.update x i true)))
            = ic (L.filter fun p => decide (p.1 ≠ i)) := by
          funext x
          rw [ic_upd L i false h0, ic_upd_false L i true h1]
          simp
        rw [e]
        exact E.ind s _ (by have := filter_len_lt L i true h1; omega)
    · by_cases h1 : ∀ p ∈ L, p.1 = i → p.2 = true
      · have e : (fun x => Bool.xor (ic L (Function.update x i false)) (ic L (Function.update x i true)))
            = ic (L.filter fun p => decide (p.1 ≠ i)) := by
          funext x
          rw [ic_upd_false L i false h0, ic_upd L i true h1]
          simp
        rw [e]
        exact E.ind s _ (by have := filter_len_lt L i false h0; omega)
      · have e : (fun x => Bool.xor (ic L (Function.update x i false)) (ic L (Function.update x i true)))
            = fun _ => false := by
          funext x
          rw [ic_upd_false L i false h0, ic_upd_false L i true h1]
          simp
        rw [e]
        exact E.zero s
  | add a b' _ _ iha ihb =>
    intro s ht
    have e : (fun x => Bool.xor
        (Bool.xor (a (Function.update x i false)) (b' (Function.update x i false)))
        (Bool.xor (a (Function.update x i true)) (b' (Function.update x i true)))) =
        fun x => Bool.xor
          (Bool.xor (a (Function.update x i false)) (a (Function.update x i true)))
          (Bool.xor (b' (Function.update x i false)) (b' (Function.update x i true))) := by
      funext x
      exact xor4 _ _ _ _
    show E m s (fun x => Bool.xor
        (Bool.xor (a (Function.update x i false)) (b' (Function.update x i false)))
        (Bool.xor (a (Function.update x i true)) (b' (Function.update x i true))))
    rw [e]
    exact E.add s _ _ (iha s ht) (ihb s ht)

theorem E_zero_deg {t : ℕ} {h : (Fin m → Bool) → Bool} (hE : E m t h) :
    t = 0 → h = (fun _ => false) ∨ h = (fun _ => true) := by
  induction hE with
  | zero => intro _; left; rfl
  | ind L hL =>
    intro ht
    subst ht
    right
    have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    funext x
    simp [ic]
  | add a b' _ _ iha ihb =>
    intro ht
    rcases iha ht with rfl | rfl <;> rcases ihb ht with rfl | rfl <;>
      first
        | (left; funext x; simp; done)
        | (right; funext x; simp; done)

/-- A tree of depth `d`, with `L` constraints already imposed, is in `E (|L| + d)`. -/
theorem E_tree : ∀ (T : DTree m) (L : List (Fin m × Bool)),
    E m (L.length + T.depth) (fun x => ic L x && T.eval x)
  | .leaf b, L => by
    cases b
    · have e : (fun x => ic L x && (DTree.leaf (m := m) false).eval x) = fun _ => false := by
        funext x; simp [DTree.eval]
      rw [e]
      exact E.zero _
    · have e : (fun x => ic L x && (DTree.leaf (m := m) true).eval x) = ic L := by
        funext x; simp [DTree.eval]
      rw [e]
      exact E.ind _ L (by simp [DTree.depth])
  | .node i lo hi, L => by
    have h1 := E_tree hi (L ++ [(i, true)])
    have h0 := E_tree lo (L ++ [(i, false)])
    have h1' := E_mono h1 (L.length + (DTree.node i lo hi).depth)
      (by simp only [DTree.depth, List.length_append, List.length_singleton]; omega)
    have h0' := E_mono h0 (L.length + (DTree.node i lo hi).depth)
      (by simp only [DTree.depth, List.length_append, List.length_singleton]; omega)
    have hsnoc : ∀ (b : Bool) (x : Fin m → Bool),
        ic (L ++ [(i, b)]) x = (ic L x && decide (x i = b)) := by
      intro b x
      unfold ic
      rw [← Bool.decide_and, decide_eq_decide]
      constructor
      · intro h
        exact ⟨fun p hp => h p (List.mem_append.2 (Or.inl hp)), h (i, b) (by simp)⟩
      · rintro ⟨h1, h2⟩ p hp
        rcases List.mem_append.1 hp with hp | hp
        · exact h1 p hp
        · have : p = (i, b) := by simpa using hp
          subst this
          exact h2
    have heq : (fun x => ic L x && (DTree.node i lo hi).eval x) =
        fun x => Bool.xor (ic (L ++ [(i, true)]) x && hi.eval x)
          (ic (L ++ [(i, false)]) x && lo.eval x) := by
      funext x
      rw [hsnoc, hsnoc]
      simp only [DTree.eval]
      cases hx : x i <;> cases hI : ic L x <;> cases hh : hi.eval x <;> cases hl : lo.eval x <;>
        simp
    rw [heq]
    exact E.add _ _ _ h1' h0'

theorem E_of_depth (T : DTree m) {t : ℕ} (hT : T.depth ≤ t) : E m t T.eval := by
  have h := E_tree T []
  have e : (fun x => ic [] x && T.eval x) = T.eval := by
    funext x; simp [ic]
  rw [e] at h
  exact E_mono h t (by simpa using hT)

/-! ### The Reed-Muller bound -/

/-- `h` depends only on the coordinates in `V`. -/
def Ind (V : Finset (Fin m)) (h : (Fin m → Bool) → Bool) : Prop :=
  ∀ x y : Fin m → Bool, (∀ i ∈ V, x i = y i) → h x = h y

theorem E_weight : ∀ (n : ℕ) (V : Finset (Fin m)), V.card = n → ∀ (t : ℕ) (h : (Fin m → Bool) → Bool),
    E m t h → Ind V h → h ≠ (fun _ => false) → 2 ^ m ≤ 2 ^ t * wt h := by
  intro n
  induction n with
  | zero =>
    intro V hV t h hE hI hne
    have hV0 : V = ∅ := Finset.card_eq_zero.1 hV
    subst hV0
    obtain ⟨x0, hx0⟩ : ∃ x0, h x0 = true := by
      by_contra hcon
      push_neg at hcon
      apply hne
      funext x
      simpa using hcon x
    have hconst : h = fun _ => true := by
      funext x
      rw [hI x x0 (fun i hi => by simp at hi)]
      exact hx0
    rw [hconst]
    exact wt_const_le t
  | succ n ih =>
    intro V hV t h hE hI hne
    have hpos : 0 < V.card := by omega
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hpos
    have hV' : (V.erase i).card = n := by
      rw [Finset.card_erase_of_mem hi]; omega
    have hI0 : Ind (V.erase i) (fun x => h (Function.update x i false)) := by
      intro x y hxy
      apply hI
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · simpa [Function.update_apply, hji] using hxy j (Finset.mem_erase.2 ⟨hji, hj⟩)
    have hI1 : Ind (V.erase i) (fun x => h (Function.update x i true)) := by
      intro x y hxy
      apply hI
      intro j hj
      by_cases hji : j = i
      · subst hji; simp
      · simpa [Function.update_apply, hji] using hxy j (Finset.mem_erase.2 ⟨hji, hj⟩)
    have hIg : Ind (V.erase i) (fun x => Bool.xor (h (Function.update x i false))
        (h (Function.update x i true))) := by
      intro x y hxy
      have a : h (Function.update x i false) = h (Function.update y i false) := hI0 x y hxy
      have b : h (Function.update x i true) = h (Function.update y i true) := hI1 x y hxy
      show Bool.xor (h (Function.update x i false)) (h (Function.update x i true)) =
        Bool.xor (h (Function.update y i false)) (h (Function.update y i true))
      rw [a, b]
    have hsplit := wt_split i h
    rcases t with _ | s
    · rcases E_zero_deg hE rfl with h0 | h0
      · exact absurd h0 hne
      · rw [h0]; exact wt_const_le 0
    · have hE0 := E_asg i false hE
      have hE1 := E_asg i true hE
      have hEg := E_der i hE s rfl
      by_cases hz0 : (fun x => h (Function.update x i false)) = fun _ => false
      · have e0 : ∀ x, h (Function.update x i false) = false := fun x => congrFun hz0 x
        have hg_eq : (fun x => Bool.xor (h (Function.update x i false)) (h (Function.update x i true)))
            = fun x => h (Function.update x i true) := by
          funext x; simp [e0 x]
        have hgne : (fun x => Bool.xor (h (Function.update x i false)) (h (Function.update x i true)))
            ≠ fun _ => false := by
          intro hg
          rw [hg_eq] at hg
          have e1 : ∀ x, h (Function.update x i true) = false := fun x => congrFun hg x
          apply hne
          funext x
          rw [eval_split h i x]
          by_cases hxi : x i = true
          · simp [hxi, e1 x]
          · simp [hxi, e0 x]
        have := ih (V.erase i) hV' s _ hEg hIg hgne
        rw [hg_eq] at this
        have hw0 : wt (fun x => h (Function.update x i false)) = 0 := by
          rw [hz0]; exact wt_false
        rw [hw0] at hsplit
        have hw1 : wt (fun x => h (Function.update x i true)) = 2 * wt h := by omega
        rw [hw1] at this
        calc 2 ^ m ≤ 2 ^ s * (2 * wt h) := this
          _ = 2 ^ (s + 1) * wt h := by ring
      · by_cases hz1 : (fun x => h (Function.update x i true)) = fun _ => false
        · have e1 : ∀ x, h (Function.update x i true) = false := fun x => congrFun hz1 x
          have hg_eq : (fun x => Bool.xor (h (Function.update x i false)) (h (Function.update x i true)))
              = fun x => h (Function.update x i false) := by
            funext x; simp [e1 x]
          have hgne : (fun x => Bool.xor (h (Function.update x i false)) (h (Function.update x i true)))
              ≠ fun _ => false := by
            intro hg
            rw [hg_eq] at hg
            exact hz0 hg
          have := ih (V.erase i) hV' s _ hEg hIg hgne
          rw [hg_eq] at this
          have hw1 : wt (fun x => h (Function.update x i true)) = 0 := by
            rw [hz1]; exact wt_false
          rw [hw1] at hsplit
          have hw0 : wt (fun x => h (Function.update x i false)) = 2 * wt h := by omega
          rw [hw0] at this
          calc 2 ^ m ≤ 2 ^ s * (2 * wt h) := this
            _ = 2 ^ (s + 1) * wt h := by ring
        · have a0 := ih (V.erase i) hV' (s + 1) _ hE0 hI0 hz0
          have a1 := ih (V.erase i) hV' (s + 1) _ hE1 hI1 hz1
          have h2 : 2 * 2 ^ m ≤ 2 * (2 ^ (s + 1) * wt h) := by
            calc 2 * 2 ^ m = 2 ^ m + 2 ^ m := by ring
              _ ≤ 2 ^ (s + 1) * wt (fun x => h (Function.update x i false)) +
                  2 ^ (s + 1) * wt (fun x => h (Function.update x i true)) := Nat.add_le_add a0 a1
              _ = 2 ^ (s + 1) * (2 * wt h) := by rw [hsplit]; ring
              _ = 2 * (2 ^ (s + 1) * wt h) := by ring
          exact Nat.le_of_mul_le_mul_left h2 (by norm_num)

/-- **Lemma 7.4, first claim** (proof). -/
theorem dt_dist_aux {t : ℕ} {f g : (Fin m → Bool) → Bool} (hf : f ∈ DT m t) (hg : g ∈ DT m t)
    (hfg : f ≠ g) : 2 ^ m ≤ 2 ^ t * hammingDist f g := by
  obtain ⟨T1, h1, rfl⟩ := mem_DT.1 hf
  obtain ⟨T2, h2, rfl⟩ := mem_DT.1 hg
  have e := E.add t _ _ (E_of_depth T1 h1) (E_of_depth T2 h2)
  rw [ham_eq_wt]
  refine E_weight _ Finset.univ rfl t _ e ?_ ?_
  · intro x y hxy
    have : x = y := funext (fun i => hxy i (Finset.mem_univ i))
    rw [this]
  · intro hz
    apply hfg
    funext x
    exact (xor_eq_false_iff _ _).1 (congrFun hz x)

end LocalCount.DecisionTree
