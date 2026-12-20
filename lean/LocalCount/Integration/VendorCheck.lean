/-
Build check for the vendored Blackthorn closure (lean/vendor). Not imported by `LocalCount`;
CI builds it as its own target. The declarations below are the ones the v1.1 integration uses.
-/
import HadamardCount.LatticePoints.BinomialBound
import HadamardCount.LatticePoints.Gaussian.GramCovolume
import HadamardCount.Counting.SingleScale.StableBallCount
import HadamardCount.Counting.Multiscale.MultiscaleStages
import Submission.Uncrossing

#check @HadamardCount.LatticePoints.log_card_ball_le
#check @HadamardCount.LatticePoints.weaklyStableGram_iff_covolumeLowerBound
#check @HadamardCount.SingleScale.small_sublattice_vectors_ncard_le_of_short_vectors
#check @HadamardCount.Multiscale.exists_catalogue_span_vectors
#check @Submission.Uncrossing.det_eq_sqrt_gram_any_basis
#check @Submission.Uncrossing.det_pos

#print axioms HadamardCount.LatticePoints.log_card_ball_le
#print axioms HadamardCount.LatticePoints.weaklyStableGram_iff_covolumeLowerBound
#print axioms HadamardCount.SingleScale.small_sublattice_vectors_ncard_le_of_short_vectors
#print axioms HadamardCount.Multiscale.exists_catalogue_span_vectors
#print axioms Submission.Uncrossing.det_eq_sqrt_gram_any_basis
#print axioms Submission.Uncrossing.det_pos
