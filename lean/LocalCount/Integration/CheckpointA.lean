import LocalCount.Final
import LocalCount.Integration.DualVolume

/-!
# Checkpoint A

The three rational inputs of `AllInputs` (the height data, the quotient volume identity and the dual
volume identity) are discharged by `gramHeight`; only the ball and catalogue estimates remain.
-/

noncomputable section

namespace LocalCount.Integration

/-- Theorem 1.2 from the ball estimate and the catalogue estimate alone. -/
theorem local_count_of_ball_catalogue
    (ball : LocalCount.L4Plus.BallEstimate) (cat : LocalCount.L4Plus.D2.CatalogueEstimate) :
    LocalCount.LocalCountStatement :=
  LocalCount.local_count_of_inputs ⟨gramHeight, quot_vol_gram, ball, dual_vol_gram, cat⟩

end LocalCount.Integration

#print axioms LocalCount.Integration.local_count_of_ball_catalogue
#print axioms LocalCount.Integration.quot_vol_gram
#print axioms LocalCount.Integration.dual_vol_gram
#print axioms LocalCount.Integration.Hq_submod
#print axioms LocalCount.Integration.Hq_E
