import LocalCount.Integration.CheckpointA
import LocalCount.Integration.Ball
import LocalCount.Integration.Catalogue

/-!
# Checkpoint B

The ball estimate and the catalogue estimate, proved from Blackthorn's lattice results, and Theorem 1.2
with no remaining hypotheses.
-/

noncomputable section

namespace LocalCount.Integration

/-- The ball estimate (an input of `AllInputs`), proved. -/
theorem ball_estimate : LocalCount.L4Plus.BallEstimate := ball_estimate_aux

/-- The catalogue estimate (an input of `AllInputs`), proved. -/
theorem catalogue_estimate : LocalCount.L4Plus.D2.CatalogueEstimate := catalogue_estimate_aux

end LocalCount.Integration

namespace LocalCount

/-- Theorem 1.2, with no remaining hypotheses. -/
theorem local_count : LocalCountStatement :=
  LocalCount.Integration.local_count_of_ball_catalogue
    LocalCount.Integration.ball_estimate LocalCount.Integration.catalogue_estimate

end LocalCount

#print axioms LocalCount.Integration.ball_estimate
#print axioms LocalCount.Integration.catalogue_estimate
#print axioms LocalCount.local_count
