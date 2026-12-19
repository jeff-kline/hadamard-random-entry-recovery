import LocalCount.L4Plus.ProjOrth
import LocalCount.L4Plus.ImageCard
import LocalCount.L4Plus.DualBound
import LocalCount.L4Plus.DualInputs
import LocalCount.L4Plus.CheapClasses

-- Axiom report for L4+ packages B and D1 (run with `lake env lean L4PlusBAudit.lean`).
#print axioms LocalCount.L4Plus.Proj.mem_orth
#print axioms LocalCount.L4Plus.Proj.projU_mem
#print axioms LocalCount.L4Plus.Proj.coprojU_mem_orth
#print axioms LocalCount.L4Plus.Proj.proj_unique
#print axioms LocalCount.L4Plus.Proj.ker_projU
#print axioms LocalCount.L4Plus.Proj.ker_coprojU
#print axioms LocalCount.L4Plus.Proj.dot_self_split
#print axioms LocalCount.L4Plus.Proj.dim_split
#print axioms LocalCount.L4Plus.Proj.inf_orth_inf_orth
#print axioms LocalCount.L4Plus.Proj.card_image_eq_of_rel
#print axioms LocalCount.L4Plus.Proj.classesMod_eq_card_coproj_sub
#print axioms LocalCount.L4Plus.Proj.classesMod_orth_eq_card_proj
#print axioms LocalCount.L4Plus.log_dualBound_le

-- Package D2
#print axioms LocalCount.L4Plus.D2.lower_dual
#print axioms LocalCount.L4Plus.D2.proj_mem_dual
#print axioms LocalCount.L4Plus.D2.cheap_classes_bound
#print axioms LocalCount.L4Plus.D2.cheap_classes
