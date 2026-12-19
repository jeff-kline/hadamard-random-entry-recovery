import LocalCount.L4Plus.Minimizer
import LocalCount.L4Plus.QuotCount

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
