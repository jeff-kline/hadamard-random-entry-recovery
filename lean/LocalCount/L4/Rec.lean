import LocalCount.L4.Strip
import LocalCount.L4.RecArith

/-!
# The dense recursion (plan D3)

Strong induction on the width `m` of the unknown leading square: two strips (rows, then
transposed columns) reduce `m` to `l = ⌈m/2⌉` at a cost paid by `Fa a m - Fa a l` and
`Fa b m - Fa b l`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.L4

/-- Rows `l, …, l + t - 1` as elements of `Fin n`. -/
def rowIdx (n l t : ℕ) (h : l + t ≤ n) : Fin t → Fin n :=
  fun i => ⟨l + i.1, lt_of_lt_of_le (Nat.add_lt_add_left i.2 l) h⟩

lemma castLE_inj {w n : ℕ} (h : w ≤ n) : Function.Injective (Fin.castLE h) := by
  intro x y e
  apply Fin.ext
  simpa using congrArg Fin.val e

lemma exists_castLE {w n : ℕ} (h : w ≤ n) (c : Fin n) (hc : c.val < w) :
    ∃ k : Fin w, Fin.castLE h k = c :=
  ⟨⟨c.val, hc⟩, Fin.ext rfl⟩

lemma exists_rowIdx {n l t : ℕ} (h : l + t ≤ n) (x : Fin n) (h1 : l ≤ x.val)
    (h2 : x.val < l + t) : ∃ i : Fin t, rowIdx n l t h i = x :=
  ⟨⟨x.val - l, by omega⟩, Fin.ext (show l + (x.val - l) = x.val by omega)⟩

lemma not_range_castLE {w n : ℕ} (h : w ≤ n) (x : Fin n) (hx : ∀ k : Fin w, Fin.castLE h k ≠ x) :
    w ≤ x.val := by
  by_contra hlt
  push_neg at hlt
  exact hx ⟨x.val, hlt⟩ (Fin.ext rfl)

lemma one_le_two_pow_real (k : ℕ) : (1 : ℝ) ≤ 2 ^ k := by
  exact_mod_cast Nat.one_le_two_pow

lemma base_case {n m : ℕ} (hmn : m ≤ n) (hsq : m * m ≤ n) (G : Finset (SignMatrix n))
    (hag : ∀ Y ∈ G, ∀ Y' ∈ G, ∀ i c : Fin n, (m ≤ i.val ∨ m ≤ c.val) → Y i c = Y' i c) :
    logc G ≤ (n : ℝ) * Real.log 2 := by
  let φ : SignMatrix n → (Fin m × Fin m → Bool) :=
    fun Y p => Y (Fin.castLE hmn p.1) (Fin.castLE hmn p.2)
  have hinj : Set.InjOn φ (G : Set (SignMatrix n)) := by
    intro Y hY Y' hY' h
    funext i c
    by_cases hic : m ≤ i.val ∨ m ≤ c.val
    · exact hag Y hY Y' hY' i c hic
    · push_neg at hic
      exact congrFun h (⟨i.val, hic.1⟩, ⟨c.val, hic.2⟩)
  have hcard : G.card ≤ 2 ^ (m * m) := by
    calc G.card ≤ (Finset.univ : Finset (Fin m × Fin m → Bool)).card :=
          Finset.card_le_card_of_injOn φ (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 ^ (m * m) := by simp [Fintype.card_fun, Fintype.card_prod]
  have hcardR : (G.card : ℝ) ≤ (2 : ℝ) ^ (m * m) := by exact_mod_cast hcard
  have hsqR : ((m * m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsq
  calc logc G ≤ Real.log ((2 : ℝ) ^ (m * m)) :=
        logc_le_of_card_le hcardR (one_le_two_pow_real _)
    _ = ((m * m : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
    _ ≤ (n : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hsqR (Real.log_nonneg (by norm_num))

/-- **The dense recursion.** -/
theorem rec_bound {n : ℕ} {B : ℝ} (hB1 : 1 ≤ B) (hB : RowsBound B) (hn : 4 ≤ n)
    (H : SignMatrix n) (a b : ℕ → ℕ) (ha : Antitone a) (hb : Antitone b) :
    ∀ m : ℕ, m ≤ n → ∀ G : Finset (SignMatrix n), G.Nonempty → (∀ Y ∈ G, IsHadamard Y) →
      (∀ Y ∈ G, ∀ i : Fin n, rdist H Y i ≤ a i) → (∀ Y ∈ G, ∀ c : Fin n, cdist H Y c ≤ b c) →
      (∀ Y ∈ G, ∀ Y' ∈ G, ∀ i c : Fin n, (m ≤ i.val ∨ m ≤ c.val) → Y i c = Y' i c) →
      logc G ≤ 24 * B * (Fa a m + Fa b m) / Real.log n + 6 * B * (m : ℝ) ^ ((39 : ℝ) / 20) +
        (n : ℝ) * Real.log 2 := by
  intro m
  refine Nat.strong_induction_on m ?_
  intro m ih
  intro hmn G hG hhad hrow hcol hag
  have hB0 : 0 ≤ B := by linarith
  have hx : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  by_cases hsq : m * m ≤ n
  · have h := base_case hmn hsq G hag
    have h1 : 0 ≤ 24 * B * (Fa a m + Fa b m) / Real.log n :=
      div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0)
        (add_nonneg (Fa_nonneg _ _) (Fa_nonneg _ _))) hx.le
    have h2 : 0 ≤ 6 * B * (m : ℝ) ^ ((39 : ℝ) / 20) :=
      mul_nonneg (mul_nonneg (by norm_num) hB0) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  · push_neg at hsq
    have hm3 : 3 ≤ m := by
      by_contra h
      have h2 : m ≤ 2 := by omega
      have h3 : m * m ≤ 2 * 2 := Nat.mul_le_mul h2 h2
      omega
    obtain ⟨l, hl⟩ : ∃ l, l = (m + 1) / 2 := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = m - l := ⟨_, rfl⟩
    have hl2 : 2 ≤ l := by omega
    have hlm : l < m := by omega
    have htl : t ≤ l := by omega
    have hlt : l + t ≤ n := by omega
    have hln : l ≤ n := by omega
    obtain ⟨Y0, hY0⟩ := hG
    have hG : G.Nonempty := ⟨Y0, hY0⟩
    -- first strip: rows l..m-1, columns 0..m-1
    have hag1 : ∀ Y ∈ G, ∀ i x, (∀ k, Fin.castLE hmn k ≠ x) →
        Y (rowIdx n l t hlt i) x = Y0 (rowIdx n l t hlt i) x := by
      intro Y hY i x hx'
      exact hag Y hY Y0 hY0 (rowIdx n l t hlt i) x (Or.inr (not_range_castLE hmn x hx'))
    have hu1 : ∀ Y ∈ G, ∀ i, (univ.filter fun k : Fin m =>
        H (rowIdx n l t hlt i) (Fin.castLE hmn k) ≠ Y (rowIdx n l t hlt i) (Fin.castLE hmn k)).card
        ≤ a l := by
      intro Y hY i
      calc _ ≤ rdist H Y (rowIdx n l t hlt i) := by
            unfold rdist
            refine Finset.card_le_card_of_injOn (Fin.castLE hmn) (fun k hk => ?_)
              (fun x _ y _ h => castLE_inj hmn h)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        _ ≤ a (rowIdx n l t hlt i).val := hrow Y hY _
        _ ≤ a l := ha (Nat.le_add_right l i.1)
    obtain ⟨G1, hG1G, hG1ne, hG1c, hlog1⟩ :=
      strip_step (n := n) (t := t) (w := m) hB1 hB (fun Y => Y) G hG
        (fun Y hY => hhad Y hY) H Y0 (rowIdx n l t hlt) (Fin.castLE hmn)
        (castLE_inj hmn) hag1 (by omega) (by omega) (a l) hu1
    obtain ⟨Y1, hY1⟩ := hG1ne
    -- second strip (transposed): columns l..m-1, rows 0..l-1
    have hag2 : ∀ Y ∈ G1, ∀ j x, (∀ k, Fin.castLE hln k ≠ x) →
        transM Y (rowIdx n l t hlt j) x = transM Y1 (rowIdx n l t hlt j) x := by
      intro Y hY j x hx'
      have hlx := not_range_castLE hln x hx'
      by_cases hmx : m ≤ x.val
      · exact hag Y (hG1G hY) Y1 (hG1G hY1) x (rowIdx n l t hlt j) (Or.inl hmx)
      · push_neg at hmx
        obtain ⟨i', hi'⟩ := exists_rowIdx hlt x hlx (by omega)
        obtain ⟨k', hk'⟩ := exists_castLE hmn (rowIdx n l t hlt j) (by
          show l + j.val < m
          have := j.2
          omega)
        have h := hG1c Y hY Y1 hY1 i' k'
        rw [hi', hk'] at h
        exact h
    have hu2 : ∀ Y ∈ G1, ∀ j, (univ.filter fun k : Fin l =>
        transM H (rowIdx n l t hlt j) (Fin.castLE hln k) ≠
          transM Y (rowIdx n l t hlt j) (Fin.castLE hln k)).card ≤ b l := by
      intro Y hY j
      calc _ ≤ cdist H Y (rowIdx n l t hlt j) := by
            unfold cdist
            refine Finset.card_le_card_of_injOn (Fin.castLE hln) (fun k hk => ?_)
              (fun x _ y _ h => castLE_inj hln h)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
        _ ≤ b (rowIdx n l t hlt j).val := hcol Y (hG1G hY) _
        _ ≤ b l := hb (Nat.le_add_right l j.1)
    obtain ⟨G2, hG2G1, hG2ne, hG2c, hlog2⟩ :=
      strip_step (n := n) (t := t) (w := l) hB1 hB transM G1 ⟨Y1, hY1⟩
        (fun Y hY => isHadamard_transM (hhad Y (hG1G hY))) (transM H) (transM Y1)
        (rowIdx n l t hlt) (Fin.castLE hln) (castLE_inj hln) hag2 hl2 htl (b l) hu2
    have hG2G : G2 ⊆ G := fun Y hY => hG1G (hG2G1 hY)
    -- the residual family agrees outside the leading l × l square
    have hag3 : ∀ Y ∈ G2, ∀ Y' ∈ G2, ∀ i c : Fin n, (l ≤ i.val ∨ l ≤ c.val) → Y i c = Y' i c := by
      intro Y hY Y' hY' i c hic
      by_cases hbig : m ≤ i.val ∨ m ≤ c.val
      · exact hag Y (hG2G hY) Y' (hG2G hY') i c hbig
      · push_neg at hbig
        by_cases hli : l ≤ i.val
        · obtain ⟨i', hi'⟩ := exists_rowIdx hlt i hli (by omega)
          obtain ⟨k', hk'⟩ := exists_castLE hmn c hbig.2
          have h := hG1c Y (hG2G1 hY) Y' (hG2G1 hY') i' k'
          rw [hi', hk'] at h
          exact h
        · push_neg at hli
          have hlc : l ≤ c.val := by
            rcases hic with h | h
            · omega
            · exact h
          obtain ⟨j', hj'⟩ := exists_rowIdx hlt c hlc (by omega)
          obtain ⟨k', hk'⟩ := exists_castLE hln i hli
          have h := hG2c Y hY Y' hY' j' k'
          rw [hj', hk'] at h
          exact h
    have hih := ih l hlm hln G2 hG2ne (fun Y hY => hhad Y (hG2G hY))
      (fun Y hY => hrow Y (hG2G hY)) (fun Y hY => hcol Y (hG2G hY)) hag3
    have harith := rec_arith hB1 (n := n) (m := m) (l := l) a b ha hb (by omega) hm3 hsq hl
      ((n : ℝ) * Real.log 2)
    linarith

end LocalCount.L4
