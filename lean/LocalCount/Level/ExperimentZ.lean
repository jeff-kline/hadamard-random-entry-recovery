import LocalCount.Level.Experiment

/-!
# The experiment of Lemma 3.2: the greedy sum `Z` (plan item E2)

For `ω : Fin c → Ω0 ν`, `yseq ω n = Y_n` (and `0` for `n ≥ c`), `Zfin ω = ∑ τ_i Y_i` with greedy signs.
`normSq_Zfin_le` : `‖Z‖² ≤ c w`. `Zfin_mem` : `Z` is the value of an admissible representation of
length `k * c` over `Zs`, i.e. `Z ∈ 𝒴_{kc}(𝒞)` when `Zs = 𝒵(𝒞)`.
-/

open Finset

noncomputable section
open Classical

namespace LocalCount.Level
namespace Experiment

variable {m : ℕ} {Zs : Finset (IVec m)} {k u : ℕ} {ν : TypeDist Zs k u} {c : ℕ}

/-- The sequence `Y_0, …, Y_{c-1}, 0, 0, …`. -/
def yseq (ω : Fin c → Ω0 ν) (n : ℕ) : IVec m := if h : n < c then Y0 (ω ⟨n, h⟩) else 0

/-- The greedy signed sum `Z = ∑ τ_i Y_i`. -/
def Zfin (ω : Fin c → Ω0 ν) : IVec m := gsum (yseq ω) c

lemma yseq_normSq_le (ω : Fin c → Ω0 ν) (n : ℕ) : normSq (yseq ω n) ≤ (k : ℤ) * u := by
  unfold yseq
  split_ifs with h
  · exact Y0_normSq_le _
  · have h0 : normSq (0 : IVec m) = 0 := by simp [normSq]
    rw [h0]
    positivity

/-- **`‖Z‖² ≤ ∑‖Y_i‖² ≤ c w`.** -/
lemma normSq_Zfin_le (ω : Fin c → Ω0 ν) : normSq (Zfin ω) ≤ (c : ℤ) * ((k : ℤ) * u) :=
  normSq_gsum_le_mul (yseq ω) c _ (yseq_normSq_le ω)

lemma normSq_Zfin_le_sum (ω : Fin c → Ω0 ν) :
    normSq (Zfin ω) ≤ ∑ h ∈ Finset.range c, normSq (yseq ω h) :=
  normSq_gsum_le (yseq ω) c

lemma Zfin_eq (ω : Fin c → Ω0 ν) :
    Zfin ω = ∑ i : Fin c, sg (gb (yseq ω) i.1) • Y0 (ω i) := by
  unfold Zfin
  rw [gsum_eq, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : yseq ω i.1 = Y0 (ω i) := by
    unfold yseq
    rw [dif_pos i.2]
  rw [this]

/-- **`Z ∈ 𝒴_{kc}`**: `Z` is the value of an admissible representation of length `k * c`. -/
theorem Zfin_mem (ω : Fin c → Ω0 ν) :
    Zfin ω ∈ (reps Zs (k * c) u).image Rep.val := by
  rw [Finset.mem_image]
  have hρ : ∀ i, R0 (ω i) ∈ reps Zs k u := fun i => (T0 (ω i)).sub (R0_mem (ω i))
  refine ⟨concatRep (fun i : Fin c => gb (yseq ω) i.1) (fun i => R0 (ω i)), ?_, ?_⟩
  · apply concat_mem_reps
    · intro i ℓ
      exact (mem_reps_prop (hρ i)).2 ℓ
    · refine le_trans (le_of_eq (congrArg normSq (Zfin_eq ω).symm)) ?_
      have h := normSq_Zfin_le ω
      push_cast
      linarith
  · rw [concatRep_val]
    exact (Zfin_eq ω).symm

end Experiment
end LocalCount.Level
