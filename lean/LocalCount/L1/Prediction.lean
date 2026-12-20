import LocalCount.Defs
import LocalCount.L1.Gibbs
import LocalCount.L1.Sampling

/-!
# Corollary 1.5 (prediction), conditional on Theorem 1.2: counting route

For a fixed mask `M`, label `X ∈ F` by (its restriction to `M`, the distance from `X` to the
majority-vote matrix `Ĥ(M,X)`); a class has a common `Ĥ`, so its size is a local count; the Gibbs
lemma then bounds `log |F|`; averaging over masks gives the statement.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount
namespace L1

lemma C_nonneg {C : ℝ} (hC : LocalCountBound C) : 0 ≤ C := by
  unfold LocalCountBound at hC
  have h := hC 2 le_rfl (fun _ _ => true) 2 le_rfl (by norm_num)
  have h0 := Real.log_nonneg (le_max_left (1 : ℝ)
    (localCount (fun (_ _ : Fin 2) => true) 2 : ℝ))
  have h5 := le_trans h0 h
  have hpos : 0 < Real.log ((2 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have h6 := (le_div_iff₀ hpos).mp h5
  by_contra hneg
  push_neg at hneg
  have : C * ((2 : ℕ) : ℝ) < 0 := mul_neg_of_neg_of_pos hneg (by norm_num)
  linarith

/-- The majority-vote matrix: equal to `X` on `M`; elsewhere `true` iff the class of `X` has at
least as many `true` as `false` entries at that cell. -/
def hhat {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (X : SignMatrix n) :
    SignMatrix n := fun i j =>
  if (i, j) ∈ M then X i j else
    decide (((cls F M X).filter fun Y => Y i j = false).card ≤
      ((cls F M X).filter fun Y => Y i j = true).card)

lemma agree_symm' {n : ℕ} {M : Finset (Cell n)} {X Y : SignMatrix n} (h : AgreeOn M X Y) :
    AgreeOn M Y X := fun p hp => (h p hp).symm

lemma agree_trans' {n : ℕ} {M : Finset (Cell n)} {X Y Z : SignMatrix n} (h : AgreeOn M X Y)
    (h' : AgreeOn M Y Z) : AgreeOn M X Z := fun p hp => (h p hp).trans (h' p hp)

lemma cls_eq {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) {X Y : SignMatrix n}
    (h : AgreeOn M X Y) : cls F M Y = cls F M X := by
  unfold cls
  ext Z
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hZ, hZY⟩
    exact ⟨hZ, agree_trans' h hZY⟩
  · rintro ⟨hZ, hZX⟩
    exact ⟨hZ, agree_trans' (agree_symm' h) hZX⟩

lemma hhat_eq {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) {X Y : SignMatrix n}
    (h : AgreeOn M X Y) : hhat F M Y = hhat F M X := by
  funext i j
  unfold hhat
  by_cases hm : (i, j) ∈ M
  · rw [if_pos hm, if_pos hm]
    exact (h (i, j) hm).symm
  · rw [if_neg hm, if_neg hm, cls_eq F M h]

lemma hhat_on {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (X : SignMatrix n)
    {c : Cell n} (hc : c ∈ M) : hhat F M X c.1 c.2 = X c.1 c.2 := by
  unfold hhat
  rw [if_pos (by simpa using hc)]

/-- The label of `X`: its restriction to `M` and its distance from `Ĥ(M,X)`. -/
def lab {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) (X : SignMatrix n) :
    (↥M → Bool) × ℕ :=
  (fun p => X p.1.1 p.1.2, hdist (hhat F M X) X)

lemma lab_agree {n : ℕ} {F : Finset (SignMatrix n)} {M : Finset (Cell n)} {x y : SignMatrix n}
    (h : lab F M y = lab F M x) : AgreeOn M x y ∧ hdist (hhat F M y) y = hdist (hhat F M x) x := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  refine ⟨?_, h2⟩
  intro p hp
  have := congrFun h1 ⟨p, hp⟩
  exact this.symm

lemma fiber_log_le {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (F : Finset (SignMatrix n)) (hF : F ⊆ hadamards n) (M : Finset (Cell n))
    {x : SignMatrix n} (hx : x ∈ F) :
    Real.log (((F.filter fun y => lab F M y = lab F M x).card : ℕ) : ℝ) ≤
      C * ((n : ℝ) + (hdist (hhat F M x) x : ℝ)) / Real.log n := by
  have hC0 := C_nonneg hC
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = hdist (hhat F M x) x := ⟨_, rfl⟩
  have hsub : (F.filter fun y => lab F M y = lab F M x) ⊆
      (hadamards n).filter (fun Y => hdist (hhat F M x) Y ≤ max n D) := by
    intro y hy
    obtain ⟨hyF, hl⟩ := Finset.mem_filter.mp hy
    obtain ⟨hag, hd⟩ := lab_agree hl
    have hh := hhat_eq F M hag
    rw [Finset.mem_filter]
    refine ⟨hF hyF, ?_⟩
    rw [← hh, hd, ← hD]
    exact le_max_right _ _
  have hcard : (F.filter fun y => lab F M y = lab F M x).card ≤ localCount (hhat F M x) (max n D) :=
    Finset.card_le_card hsub
  have hd1 : n ≤ max n D := le_max_left _ _
  have hd2 : max n D ≤ n ^ 2 :=
    max_le (Nat.le_self_pow two_ne_zero n) (by rw [hD]; exact hdist_le_sq _ _)
  have hb := hC n hn (hhat F M x) (max n D) hd1 hd2
  have hpos : 0 < (F.filter fun y => lab F M y = lab F M x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hf0 : (0 : ℝ) < ((F.filter fun y => lab F M y = lab F M x).card : ℕ) := by
    exact_mod_cast hpos
  have h1 : Real.log (((F.filter fun y => lab F M y = lab F M x).card : ℕ) : ℝ) ≤
      Real.log (max 1 (localCount (hhat F M x) (max n D) : ℝ)) := by
    apply Real.log_le_log hf0
    refine le_trans ?_ (le_max_right _ _)
    exact_mod_cast hcard
  refine le_trans h1 (le_trans hb ?_)
  rw [← hD]
  apply div_le_div_of_nonneg_right _ hlog.le
  apply mul_le_mul_of_nonneg_left _ hC0
  have : max n D ≤ n + D := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  exact_mod_cast this

lemma mismatch_sum {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) {c : Cell n}
    (hc : c ∉ M) :
    ∑ X ∈ F, (if hhat F M X c.1 c.2 ≠ X c.1 c.2 then (1 : ℝ) else 0) = errMass F M c := by
  unfold errMass
  refine sum_by_class F (fun X => cls F M X) _ _ ?_
  intro x hx
  try beta_reduce
  have hfib : F.filter (fun y => cls F M y = cls F M x) = cls F M x := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyF, heq⟩ := Finset.mem_filter.mp hy
      have : y ∈ cls F M y := Finset.mem_filter.mpr ⟨hyF, fun p _ => rfl⟩
      rw [heq] at this
      exact this
    · intro hy
      obtain ⟨hyF, hag⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyF, cls_eq F M hag⟩
  rw [hfib]
  have hK : ∀ y ∈ cls F M x, cls F M y = cls F M x := fun y hy =>
    cls_eq F M (Finset.mem_filter.mp hy).2
  have hc' : (c.1, c.2) ∉ M := by simpa using hc
  have hKpos : 0 < (cls F M x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, fun p _ => rfl⟩⟩
  have hKpos' : ((cls F M x).card : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ((cls F M x).filter fun Y => Y c.1 c.2 = true).card := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = ((cls F M x).filter fun Y => Y c.1 c.2 = false).card := ⟨_, rfl⟩
  have hhy : ∀ y ∈ cls F M x, hhat F M y c.1 c.2 = decide (Q ≤ P) := by
    intro y hy
    have hag := (Finset.mem_filter.mp hy).2
    rw [hhat_eq F M hag]
    unfold hhat
    rw [if_neg hc', hQ, hP]
  -- left side
  have hL : ∑ y ∈ cls F M x, (if hhat F M y c.1 c.2 ≠ y c.1 c.2 then (1 : ℝ) else 0)
      = (min P Q : ℕ) := by
    rw [Finset.sum_congr rfl (g := fun y => if decide (Q ≤ P) ≠ y c.1 c.2 then (1 : ℝ) else 0)
      (fun y hy => by rw [hhy y hy])]
    rw [Finset.sum_boole]
    by_cases hPQ : Q ≤ P
    · have e : (cls F M x).filter (fun y => decide (Q ≤ P) ≠ y c.1 c.2)
          = (cls F M x).filter (fun Y => Y c.1 c.2 = false) := by
        apply Finset.filter_congr
        intro y _
        rw [decide_eq_true hPQ]
        cases y c.1 c.2 <;> simp
      rw [e, ← hQ, min_eq_right hPQ]
    · have hlt : P ≤ Q := by omega
      have e : (cls F M x).filter (fun y => decide (Q ≤ P) ≠ y c.1 c.2)
          = (cls F M x).filter (fun Y => Y c.1 c.2 = true) := by
        apply Finset.filter_congr
        intro y _
        rw [decide_eq_false hPQ]
        cases y c.1 c.2 <;> simp
      rw [e, ← hP, min_eq_left hlt]
  -- right side
  have hR : ∑ y ∈ cls F M x,
      (min ((((cls F M y).filter fun Y => Y c.1 c.2 = true).card : ℕ) : ℝ)
        ((((cls F M y).filter fun Y => Y c.1 c.2 = false).card : ℕ) : ℝ)) /
        ((cls F M y).card : ℝ) = (min P Q : ℕ) := by
    rw [Finset.sum_congr rfl (g := fun _ => (min ((((cls F M x).filter fun Y => Y c.1 c.2 = true).card : ℕ) : ℝ)
        ((((cls F M x).filter fun Y => Y c.1 c.2 = false).card : ℕ) : ℝ)) / ((cls F M x).card : ℝ))
      (fun y hy => by first | (rw [hK y hy]; done) | (rw [hK y hy]; simp [Nat.cast_min]))]
    rw [Finset.sum_const, nsmul_eq_mul, ← hP, ← hQ]
    push_cast
    field_simp
  rw [hL]
  first
    | exact hR.symm
    | (simp only [Nat.cast_min] at hR ⊢; exact hR.symm)

lemma dprime_sum {n : ℕ} (F : Finset (SignMatrix n)) (M : Finset (Cell n)) :
    ∑ X ∈ F, (hdist (hhat F M X) X : ℝ) = ∑ c ∈ univ \ M, errMass F M c := by
  have h1 : ∀ X, (hdist (hhat F M X) X : ℝ) =
      ∑ c ∈ univ \ M, (if hhat F M X c.1 c.2 ≠ X c.1 c.2 then (1 : ℝ) else 0) := by
    intro X
    unfold hdist
    rw [Finset.card_filter]
    push_cast
    refine (Finset.sum_subset Finset.sdiff_subset (fun c _ hc => ?_)).symm
    have hcM : c ∈ M := by
      by_contra h
      exact hc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    rw [if_neg]
    rw [hhat_on F M X hcM]
    simp
  rw [Finset.sum_congr rfl (fun X _ => h1 X), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  exact mismatch_sum F M (Finset.mem_sdiff.mp hc).2

theorem mask_bound {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (F : Finset (SignMatrix n)) (hF : F ⊆ hadamards n) (hne : F.Nonempty)
    (M : Finset (Cell n)) :
    Real.log (F.card : ℝ) ≤ (M.card : ℝ) * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) +
      C * n / Real.log n +
      C / (Real.log n * F.card) * ∑ c ∈ univ \ M, errMass F M c := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hG := gibbs F hne (lab F M)
    (fun X => C * ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) / Real.log n)
    (fun x hx => fiber_log_le hC hn F hF M hx)
  have hsub : F.image (lab F M) ⊆ (univ : Finset (↥M → Bool)) ×ˢ Finset.range (n ^ 2 + 1) := by
    intro p hp
    obtain ⟨X, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hdist_le_sq _ _))⟩
  have hkcard : (F.image (lab F M)).card ≤ 2 ^ M.card * (n ^ 2 + 1) := by
    calc (F.image (lab F M)).card ≤ ((univ : Finset (↥M → Bool)) ×ˢ Finset.range (n ^ 2 + 1)).card :=
          Finset.card_le_card hsub
      _ = 2 ^ M.card * (n ^ 2 + 1) := by
          rw [Finset.card_product, Finset.card_range, Finset.card_univ]
          simp [Fintype.card_fun]
  have hkpos : (0 : ℝ) < ((F.image (lab F M)).card : ℕ) := by
    exact_mod_cast Finset.card_pos.mpr (hne.image _)
  have hk : (((F.image (lab F M)).card : ℕ) : ℝ) ≤ (2 : ℝ) ^ M.card * ((n : ℝ) ^ 2 + 1) := by
    have := (Nat.cast_le (α := ℝ)).mpr hkcard
    push_cast at this
    exact this
  have hlogk : Real.log (((F.image (lab F M)).card : ℕ) : ℝ) ≤
      (M.card : ℝ) * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) := by
    calc Real.log (((F.image (lab F M)).card : ℕ) : ℝ)
        ≤ Real.log ((2 : ℝ) ^ M.card * ((n : ℝ) ^ 2 + 1)) := Real.log_le_log hkpos hk
      _ = (M.card : ℝ) * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hsumg : (∑ X ∈ F, C * ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) / Real.log n) / (F.card : ℝ)
      = C * n / Real.log n +
        C / (Real.log n * F.card) * ∑ c ∈ univ \ M, errMass F M c := by
    rw [← dprime_sum]
    have e1 : ∑ X ∈ F, C * ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) / Real.log n
        = C / Real.log n * ((F.card : ℝ) * n + ∑ X ∈ F, (hdist (hhat F M X) X : ℝ)) := by
      calc ∑ X ∈ F, C * ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) / Real.log n
          = ∑ X ∈ F, C / Real.log n * ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) :=
            Finset.sum_congr rfl (fun _ _ => by ring)
        _ = C / Real.log n * ∑ X ∈ F, ((n : ℝ) + (hdist (hhat F M X) X : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [e1]
    field_simp
  linarith

theorem prediction_aux {C : ℝ} (hC : LocalCountBound C) {n : ℕ} (hn : 2 ≤ n)
    (F : Finset (SignMatrix n)) (hF : F ⊆ hadamards n) (hne : F.Nonempty) {b : ℕ}
    (hb : b < n ^ 2) :
    Real.log (F.card : ℝ) ≤ b * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) +
      C * (n + ((n : ℝ) ^ 2 - b) * predErr F b) / Real.log n := by
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hFpos : (0 : ℝ) < F.card := by exact_mod_cast hne.card_pos
  have hcells : (univ : Finset (Cell n)).card = n ^ 2 := by simp [sq]
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (Nat.choose (n ^ 2) b : ℝ) := ⟨_, rfl⟩
  have hBpos : 0 < B := by
    rw [hB]; exact_mod_cast Nat.choose_pos hb.le
  have hPcard : ((powersetCard b (univ : Finset (Cell n))).card : ℝ) = B := by
    rw [Finset.card_powersetCard, hcells, hB]
  have hnb : (0 : ℝ) < (n : ℝ) ^ 2 - b := by
    have : (b : ℝ) < (n : ℝ) ^ 2 := by exact_mod_cast hb
    linarith
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = b * Real.log 2 + Real.log ((n : ℝ) ^ 2 + 1) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = predErr F b := ⟨_, rfl⟩
  have hper : ∀ M ∈ powersetCard b (univ : Finset (Cell n)),
      Real.log (F.card : ℝ) ≤ T + C * n / Real.log n +
        C / (Real.log n * F.card) * ∑ c ∈ univ \ M, errMass F M c := by
    intro M hM
    have hMc : M.card = b := (Finset.mem_powersetCard.mp hM).2
    have := mask_bound hC hn F hF hne M
    rw [hMc] at this
    rw [hT]
    linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ∑ M ∈ powersetCard b (univ : Finset (Cell n)),
      ∑ c ∈ univ \ M, errMass F M c := ⟨_, rfl⟩
  have hsum : B * Real.log (F.card : ℝ) ≤ B * (T + C * n / Real.log n) +
      C / (Real.log n * F.card) * E := by
    calc B * Real.log (F.card : ℝ)
        = ∑ M ∈ powersetCard b (univ : Finset (Cell n)), Real.log (F.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hPcard]
      _ ≤ ∑ M ∈ powersetCard b (univ : Finset (Cell n)), (T + C * n / Real.log n +
        C / (Real.log n * F.card) * ∑ c ∈ univ \ M, errMass F M c) := Finset.sum_le_sum hper
      _ = B * (T + C * n / Real.log n) + C / (Real.log n * F.card) * E := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hPcard, hE]
  have hEe : E = e * ((F.card : ℝ) * B * ((n : ℝ) ^ 2 - b)) := by
    have hden : (F.card : ℝ) * B * ((n : ℝ) ^ 2 - b) ≠ 0 := by positivity
    rw [he]
    unfold predErr
    rw [← hB, hE]
    field_simp
  have hkey : B * Real.log (F.card : ℝ) ≤
      B * (T + C * (n + ((n : ℝ) ^ 2 - b) * e) / Real.log n) := by
    have eq : B * (T + C * n / Real.log n) + C / (Real.log n * F.card) * E
        = B * (T + C * (n + ((n : ℝ) ^ 2 - b) * e) / Real.log n) := by
      rw [hEe]
      field_simp
      ring
    linarith
  have := le_of_mul_le_mul_left hkey hBpos
  rw [hT, he] at this
  linarith

end L1
end LocalCount
