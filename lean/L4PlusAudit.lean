import LocalCount.L4Plus.Minimizer
import LocalCount.L4Plus.QuotCount
import LocalCount.L4Plus.Assemble

/-! Standalone report for L4+ package A: theorem types and axioms. -/

open LocalCount.L4Plus

#check @HeightData.ldet_bot
#check @HeightData.ldet_nonneg
#check @HeightData.ldet_coord
#check @HeightData.pot_submod
#check @HeightData.exists_largest_minimizer
#check @HeightData.Phi_le
#check @HeightData.U_le
#check @HeightData.pot_U
#check @HeightData.U_largest
#check @HeightData.U_mono
#check @HeightData.U_unique
#check @HeightData.U_one_E
#check @HeightData.U_one_E_zero
#print HeightData

#print axioms HeightData.ldet_bot
#print axioms HeightData.ldet_nonneg
#print axioms HeightData.ldet_coord
#print axioms HeightData.pot_submod
#print axioms HeightData.exists_largest_minimizer
#print axioms HeightData.Phi_le
#print axioms HeightData.U_le
#print axioms HeightData.pot_U
#print axioms HeightData.U_largest
#print axioms HeightData.U_mono
#print axioms HeightData.U_unique
#print axioms HeightData.U_one_E
#print axioms HeightData.U_one_E_zero

#check @LocalCount.L4Plus.lower_quot
#check @LocalCount.L4Plus.quot_count
#print axioms LocalCount.L4Plus.lower_quot
#print axioms LocalCount.L4Plus.quot_count

/-! Package E: assembly. -/

#print LocalCount.L4Plus.AllInputs
#print LocalCount.L4Plus.Inputs
#print LocalCount.L4Plus.QuotVol
#print LocalCount.L4Plus.BallEstimate
#print LocalCount.L4Plus.Vol
#print LocalCount.L4Plus.Lower
#print LocalCount.L4Plus.Lam
#print LocalCount.L4Plus.Q
#print LocalCount.L4Plus.gramDet
#print LocalCount.L4Plus.dualBound
#print LocalCount.L4Plus.D2.DualVolIdentity
#print LocalCount.L4Plus.D2.CatalogueEstimate
#print LocalCount.L4Plus.D2.Vol
#print LocalCount.L4Plus.D2.Lower
#print LocalCount.L4Plus.D2.Lam
#print LocalCount.L4Plus.D2.Adual
#check @LocalCount.L4Plus.toLatticeFacts
#print axioms LocalCount.L4Plus.toLatticeFacts
#print axioms LocalCount.L4Plus.D2_Vol_eq
#print axioms LocalCount.L4Plus.D2_Lower_eq
#print axioms LocalCount.L4Plus.D2_Vol_eq'
#print axioms LocalCount.L4Plus.D2_Lower_eq'
#print axioms LocalCount.L4Plus.D2_Lam_eq
#print axioms LocalCount.L4Plus.toLatticeFacts_ldet
#print axioms LocalCount.L4Plus.toLatticeFacts_Phi
#print axioms LocalCount.L4Plus.toLatticeFacts_U
#print axioms LocalCount.L4Plus.toLatticeFacts_m0
#print axioms LocalCount.L4Plus.toLatticeFacts_Cnu
#print axioms LocalCount.L4Plus.toLatticeFacts_Cheap
#print axioms LocalCount.L4Plus.toLatticeFacts_U_one_E
#print axioms LocalCount.L4Plus.toLatticeFacts_U_one_E_zero
#print axioms LocalCount.L4Plus.toLatticeFacts_quot_count_empty
#print axioms LocalCount.L4Plus.toLatticeFacts_quot_count_neg
#print axioms LocalCount.L4Plus.D2.cheap_classes
