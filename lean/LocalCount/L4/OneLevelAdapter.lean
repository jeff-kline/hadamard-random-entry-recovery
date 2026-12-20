import LocalCount.L4.OneLevelHyp
import LocalCount.Level.Statements

/-!
# Adapter: the hypothesis copy equals the pinned statement

Depends on `Level.one_level`, which is proved.
-/

noncomputable section

namespace LocalCount.L4

theorem oneLevel_holds (L : LocalCount.Level.LatticeFacts) : OneLevelStatement L :=
  LocalCount.Level.one_level L

end LocalCount.L4
