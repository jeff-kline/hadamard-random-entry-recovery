import LocalCount.L4.OneLevelHyp
import LocalCount.Level.Statements

/-!
# Adapter: the hypothesis copy equals the pinned statement

Not imported by any strict closure. Depends on an unproved placeholder until Proposition 3.1 is proved.
-/

noncomputable section

namespace LocalCount.L4

theorem oneLevel_holds (L : LocalCount.Level.LatticeFacts) : OneLevelStatement L :=
  LocalCount.Level.one_level L

end LocalCount.L4
