import LocalCount.Statements
import LocalCount.L4.Main
import LocalCount.L4.OneLevelAdapter
import LocalCount.L4Plus.Assemble

/-!
# Theorem 1.2, conditional formal verification

`LocalCountStatement` (in `Statements.lean`) is the unconditional statement; the paper proves it.
Here the five lattice inputs of `L4Plus.AllInputs` are taken as hypotheses and imply it.
-/

noncomputable section

namespace LocalCount

/-- Theorem 1.2, conditional formal verification: the five lattice inputs of `AllInputs` imply
the unconditional statement. -/
theorem local_count_of_inputs (b : L4Plus.AllInputs) : LocalCountStatement :=
  L4.local_count_of_lattice (L4Plus.toLatticeFacts b)
    (L4.oneLevel_holds (L4Plus.toLatticeFacts b))

end LocalCount
