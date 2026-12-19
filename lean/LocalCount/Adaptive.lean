import LocalCount.Defs
import LocalCount.Statements
import LocalCount.Adaptive.HadamardAux

/-!
# Adaptive identification (Theorem 1.9, Corollary 1.10), statements only

A *deterministic adaptive strategy* over a finite coordinate type `ι` queries, in each round, a
finite set `Q` of coordinates of an unknown word `x : ι → Bool`; the rest of the strategy may depend
only on the answers on `Q`. When it stops it names a word. Its cost on `x` is the total number of
coordinates queried along the path of `x` (with multiplicity, an upper bound for distinct queries);
its number of rounds on `x` is the number of `ask` nodes on that path.

A binary code of length `ℓ = card ι` is a finite set `X` of words with `|X| ≥ 2`; distances are
Hamming distances (`hammingDist`). The paper's `Δ` is the minimum distance of `X`; here `Δ` is any
lower bound for it with `Δ ≥ 1`, which only weakens the round bound, and equals the paper's when
`Δ` is the minimum distance. For `1 ≤ Δ ≤ ℓ` (forced by the hypotheses), `Nat.log 2 (ℓ / Δ) = ⌊log₂(ℓ/Δ)⌋`,
so `Nat.log 2 (ℓ / Δ) + 2 = h + 1`.

Corollary 1.10 is conditional on Theorem 1.2 (`LocalCountBound C`), like the other `_of_local`
results; its constant may depend on `C`, which is absolute in the paper.
-/

open Finset

noncomputable section

namespace LocalCount.Adaptive

/-- A deterministic adaptive strategy over coordinates `ι`. -/
inductive Strategy (ι : Type) : Type
  | done (x : ι → Bool) : Strategy ι
  | ask (Q : Finset ι) (next : (Q → Bool) → Strategy ι) : Strategy ι

namespace Strategy

variable {ι : Type}

/-- The word named by the strategy when the hidden word is `x`. -/
def result : Strategy ι → (ι → Bool) → (ι → Bool)
  | done y, _ => y
  | ask _ next, x => (next fun i => x i.1).result x

/-- Number of coordinates queried along the path of `x` (counted with multiplicity). -/
def cost : Strategy ι → (ι → Bool) → ℕ
  | done _, _ => 0
  | ask Q next, x => Q.card + (next fun i => x i.1).cost x

/-- Number of rounds along the path of `x`. -/
def rounds : Strategy ι → (ι → Bool) → ℕ
  | done _, _ => 0
  | ask _ next, x => 1 + (next fun i => x i.1).rounds x

end Strategy

/-- A sign matrix as a word indexed by cells. -/
def flat {n : ℕ} (H : SignMatrix n) : Cell n → Bool := fun c => H c.1 c.2

/-- **Theorem 1.9 (adaptive identification).** There is an absolute constant `K` such that for every
binary code `X` of length `ℓ` and every `0 < p ≤ 1` with
`∑_{y ∈ X, y ≠ x} (1 - p)^{d(x,y)} ≤ 1/2` for all `x ∈ X`, a deterministic adaptive strategy of cost
at most `K p ℓ` identifies every codeword, in at most `(h + 1)²` rounds,
`h = 1 + ⌊log₂(ℓ/Δ)⌋`. Here `Δ ≥ 1` may be any lower bound for the minimum distance. -/
theorem adaptive_identification :
    ∃ K : ℝ, ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset (ι → Bool)) (p : ℝ) (Δ : ℕ),
      2 ≤ X.card → 0 < p → p ≤ 1 → 1 ≤ Δ →
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y → Δ ≤ hammingDist x y) →
      (∀ x ∈ X, ∑ y ∈ X.erase x, (1 - p) ^ hammingDist x y ≤ 1 / 2) →
      ∃ S : Strategy ι, ∀ x ∈ X, S.result x = x ∧
        (S.cost x : ℝ) ≤ K * p * Fintype.card ι ∧
        S.rounds x ≤ (Nat.log 2 (Fintype.card ι / Δ) + 2) ^ 2 := by
  sorry

/-- **Corollary 1.10 (adaptive identification of Hadamard matrices)**, conditional on Theorem 1.2
with constant `C`. There is a constant `K'` such that for every `n ≥ 2` with `𝓗_n ≠ ∅`, a
deterministic adaptive strategy identifies every member of `𝓗_n` with at most `K' n² / log n` entry
queries, in at most `K' (log n)²` rounds. -/
theorem adaptive_hadamard_of_local {C : ℝ} (hC : LocalCountBound C) :
    ∃ K' : ℝ, ∀ n : ℕ, 2 ≤ n → (hadamards n).Nonempty →
      ∃ S : Strategy (Cell n), ∀ H ∈ hadamards n, S.result (flat H) = flat H ∧
        (S.cost (flat H) : ℝ) ≤ K' * (n : ℝ) ^ 2 / Real.log n ∧
        (S.rounds (flat H) : ℝ) ≤ K' * Real.log n ^ 2 := by
  obtain ⟨K, hK⟩ := adaptive_identification
  have hC0 := L1.C_nonneg hC
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl10 : 0 ≤ Real.log 10000 := Real.log_nonneg (by norm_num)
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = max (Real.log 10000) (2 * C + 1) + 1 / Real.log 2 ^ 2 +
      |K| * (2 * C + 1) + (3 / Real.log 2) ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ max (Real.log 10000) (2 * C + 1) := le_trans hl10 (le_max_left _ _)
  have hp1 : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
  have hp2 : 0 ≤ |K| * (2 * C + 1) := by positivity
  have hp3 : 0 ≤ (3 / Real.log 2) ^ 2 := by positivity
  refine ⟨K', ?_⟩
  intro n hn hne
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hK'0 : 0 ≤ K' := by rw [hK']; linarith
  have hinj : Function.Injective (flat : SignMatrix n → Cell n → Bool) := by
    intro H H' h
    funext i j
    exact congrFun h (i, j)
  have hham : ∀ H Y : SignMatrix n, hammingDist (flat H) (flat Y) = hdist H Y := by
    intro H Y
    unfold hammingDist hdist flat
    congr 1
  by_cases h1 : ((hadamards n).image flat).card ≤ 1
  · -- at most one matrix
    obtain ⟨H0, hH0⟩ := hne
    refine ⟨Strategy.done (flat H0), ?_⟩
    intro H hH
    have : flat H = flat H0 :=
      Finset.card_le_one.mp h1 _ (Finset.mem_image_of_mem _ hH) _ (Finset.mem_image_of_mem _ hH0)
    refine ⟨?_, ?_, ?_⟩
    · simp only [Strategy.result]; exact this.symm
    · simp only [Strategy.cost, Nat.cast_zero]; positivity
    · simp only [Strategy.rounds, Nat.cast_zero]; positivity
  · have h2 : 2 ≤ ((hadamards n).image flat).card := by omega
    by_cases hlarge : 10000 ≤ n ∧ 2 * C + 1 ≤ Real.log n
    · obtain ⟨hn4, hCl⟩ := hlarge
      have hp0 : 0 < (2 * C + 1) / Real.log n := by positivity
      have hp1' : (2 * C + 1) / Real.log n ≤ 1 := by
        rw [div_le_one hlog]; exact hCl
      have hΔ : ∀ x ∈ (hadamards n).image flat, ∀ y ∈ (hadamards n).image flat, x ≠ y →
          n ≤ hammingDist x y := by
        intro x hx y hy hxy
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hy
        rw [hham]
        exact dist_ge hH hY (fun h => hxy (by rw [h]))
      have hsum : ∀ x ∈ (hadamards n).image flat,
          ∑ y ∈ ((hadamards n).image flat).erase x,
            (1 - (2 * C + 1) / Real.log n) ^ hammingDist x y ≤ 1 / 2 := by
        intro x hx
        obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hx
        rw [← Finset.image_erase hinj, Finset.sum_image (fun a _ b _ h => hinj h)]
        simp only [hham]
        exact sum_half hC hn4 (L1.mem_hadamards.mp hH) hCl
      obtain ⟨S, hS⟩ := hK ((hadamards n).image flat) ((2 * C + 1) / Real.log n) n h2 hp0 hp1'
        (by omega) hΔ hsum
      refine ⟨S, ?_⟩
      intro H hH
      obtain ⟨hr, hc, hrd⟩ := hS (flat H) (Finset.mem_image_of_mem _ hH)
      have hcard : Fintype.card (Cell n) = n * n := by simp
      refine ⟨hr, ?_, ?_⟩
      · refine le_trans hc ?_
        rw [hcard]
        push_cast
        have e : K * ((2 * C + 1) / Real.log n) * ((n : ℝ) * n) =
            K * (2 * C + 1) * (n : ℝ) ^ 2 / Real.log n := by field_simp
        rw [e]
        have h3 : K * (2 * C + 1) ≤ K' := by
          have : K * (2 * C + 1) ≤ |K| * (2 * C + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith)
          rw [hK']; linarith
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (by positivity)) hlog.le
      · have hrd' : S.rounds (flat H) ≤ (Nat.log 2 n + 2) ^ 2 := by
          have e : Fintype.card (Cell n) / n = n := by
            rw [hcard]; exact Nat.mul_div_cancel n (by omega)
          rw [e] at hrd
          exact hrd
        have hr1 : (S.rounds (flat H) : ℝ) ≤ (((Nat.log 2 n + 2) ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hrd'
        refine le_trans hr1 (le_trans (rounds_bound hn) ?_)
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [hK']; linarith
    · have hlogle : Real.log n ≤ K' := by
        have hM : max (Real.log 10000) (2 * C + 1) ≤ K' := by rw [hK']; linarith
        rcases not_and_or.mp hlarge with h | h
        · push_neg at h
          have : Real.log n ≤ Real.log 10000 :=
            Real.log_le_log hn0 (by exact_mod_cast h.le)
          exact le_trans this (le_trans (le_max_left _ _) hM)
        · push_neg at h
          exact le_trans h.le (le_trans (le_max_right _ _) hM)
      refine ⟨Strategy.ask Finset.univ
        (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩)), ?_⟩
      intro H hH
      have hc : (Strategy.ask (Finset.univ : Finset (Cell n))
          (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩))).cost (flat H) = n * n := by
        simp [Strategy.cost]
      have hrd : (Strategy.ask (Finset.univ : Finset (Cell n))
          (fun a => Strategy.done (fun c => a ⟨c, Finset.mem_univ c⟩))).rounds (flat H) = 1 := by
        simp [Strategy.rounds]
      refine ⟨?_, ?_, ?_⟩
      · first | rfl | simp [Strategy.result]
      · rw [hc]
        push_cast
        rw [le_div_iff₀ hlog]
        nlinarith [sq_nonneg (n : ℝ)]
      · rw [hrd]
        have hln : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
        have hge : 1 / Real.log 2 ^ 2 ≤ K' := by rw [hK']; linarith
        have : 1 ≤ K' * Real.log n ^ 2 :=
          calc (1 : ℝ) = 1 / Real.log 2 ^ 2 * Real.log 2 ^ 2 := by field_simp
            _ ≤ K' * Real.log n ^ 2 :=
              mul_le_mul hge (pow_le_pow_left₀ hl2.le hln 2) (by positivity) hK'0
        exact_mod_cast this


end LocalCount.Adaptive
