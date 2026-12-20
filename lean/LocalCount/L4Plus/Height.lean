import LocalCount.Level.Defs

/-!
# L4+ package A, part 1: heights and the determinant facts

An abstract height `H : Sub m → ℕ` (the squared covolume of the integral points of a rational
subspace, in the intended model) satisfying three laws:

* `1 ≤ H V`;
* `H (E J) = 1` for every coordinate subspace;
* `H (V ⊓ W) * H (V ⊔ W) ≤ H V * H W`.

With `ld V = (1/2) log (H V)` we derive `ldet_bot`, `ldet_nonneg`, `ldet_coord` (in the exact form
of the `LatticeFacts` fields) and the submodularity of the potential `pot ld R`.
Nothing else is assumed.
-/

open LocalCount.Level

noncomputable section
open Classical

namespace LocalCount.L4Plus

/-- The height data: a natural-valued height on subspaces of every `ℚ^m`. -/
structure HeightData where
  H : ∀ {m : ℕ}, Sub m → ℕ
  one_le : ∀ {m : ℕ} (V : Sub m), 1 ≤ H V
  coord : ∀ {m : ℕ} (J : Finset (Fin m)), H (E J) = 1
  submod : ∀ {m : ℕ} (V W : Sub m), H (V ⊓ W) * H (V ⊔ W) ≤ H V * H W

namespace HeightData

variable (D : HeightData)

/-- The log-determinant `d V = (1/2) log (H V)`. -/
def ld {m : ℕ} (V : Sub m) : ℝ := Real.log (D.H V) / 2

theorem E_empty (m : ℕ) : E (∅ : Finset (Fin m)) = ⊥ := by
  ext x
  constructor
  · intro hx
    rw [Submodule.mem_bot]
    funext i
    have h1 := (Submodule.mem_iInf _).1 hx i
    have h2 := (Submodule.mem_iInf _).1 h1 (by simp)
    simpa using h2
  · intro hx
    rw [Submodule.mem_bot] at hx
    rw [hx]
    exact Submodule.zero_mem _

theorem pos_cast {m : ℕ} (V : Sub m) : (0 : ℝ) < (D.H V : ℝ) := by
  have h := D.one_le V
  have : (1 : ℝ) ≤ (D.H V : ℝ) := by exact_mod_cast h
  linarith

theorem H_bot {m : ℕ} : D.H (⊥ : Sub m) = 1 := by
  rw [← E_empty m]
  exact D.coord _

theorem ldet_bot : ∀ {m : ℕ}, D.ld (⊥ : Sub m) = 0 := by
  intro m
  simp [ld, D.H_bot]

theorem ldet_nonneg : ∀ {m : ℕ} (V : Sub m), 0 ≤ D.ld V := by
  intro m V
  have h1 : (1 : ℝ) ≤ (D.H V : ℝ) := by exact_mod_cast D.one_le V
  have h2 := Real.log_nonneg h1
  unfold ld
  linarith

theorem H_inf_coord_le {m : ℕ} (V : Sub m) (J : Finset (Fin m)) :
    D.H (V ⊓ E J) ≤ D.H V := by
  have h := D.submod V (E J)
  rw [D.coord] at h
  have h2 := D.one_le (V ⊔ E J)
  calc D.H (V ⊓ E J) = D.H (V ⊓ E J) * 1 := (mul_one _).symm
    _ ≤ D.H (V ⊓ E J) * D.H (V ⊔ E J) := Nat.mul_le_mul le_rfl h2
    _ ≤ D.H V * 1 := h
    _ = D.H V := mul_one _

theorem ld_mono {m : ℕ} {V V' : Sub m} (h : D.H V ≤ D.H V') : D.ld V ≤ D.ld V' := by
  have h1 : (D.H V : ℝ) ≤ (D.H V' : ℝ) := by exact_mod_cast h
  have h2 := Real.log_le_log (D.pos_cast V) h1
  unfold ld
  linarith

theorem ldet_coord :
    ∀ {m : ℕ} (V : Sub m) (J : Finset (Fin m)), D.ld (V ⊓ E J) ≤ D.ld V := by
  intro m V J
  exact D.ld_mono (D.H_inf_coord_le V J)

theorem pot_submod {m : ℕ} (R : ℝ) (V W : Sub m) :
    pot D.ld R (V ⊓ W) + pot D.ld R (V ⊔ W) ≤ pot D.ld R V + pot D.ld R W := by
  have h1 : (D.H (V ⊓ W) : ℝ) * (D.H (V ⊔ W) : ℝ) ≤ (D.H V : ℝ) * (D.H W : ℝ) := by
    exact_mod_cast D.submod V W
  have hl : Real.log (D.H (V ⊓ W) : ℝ) + Real.log (D.H (V ⊔ W) : ℝ)
      ≤ Real.log (D.H V : ℝ) + Real.log (D.H W : ℝ) := by
    rw [← Real.log_mul (D.pos_cast _).ne' (D.pos_cast _).ne',
      ← Real.log_mul (D.pos_cast _).ne' (D.pos_cast _).ne']
    exact Real.log_le_log (mul_pos (D.pos_cast _) (D.pos_cast _)) h1
  have hd : dim (V ⊔ W) + dim (V ⊓ W) = dim V + dim W := by
    unfold dim
    exact Submodule.finrank_sup_add_finrank_inf_eq V W
  have hdR : ((dim (V ⊔ W) : ℕ) : ℝ) + ((dim (V ⊓ W) : ℕ) : ℝ)
      = ((dim V : ℕ) : ℝ) + ((dim W : ℕ) : ℝ) := by exact_mod_cast hd
  have h2 : ((dim (V ⊔ W) : ℕ) : ℝ) * Real.log R + ((dim (V ⊓ W) : ℕ) : ℝ) * Real.log R
      = ((dim V : ℕ) : ℝ) * Real.log R + ((dim W : ℕ) : ℝ) * Real.log R := by
    rw [← add_mul, ← add_mul, hdR]
  unfold pot ld
  linarith

end HeightData

end LocalCount.L4Plus
