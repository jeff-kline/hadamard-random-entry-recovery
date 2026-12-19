import LocalCount.L4.Main
import LocalCount.L4.OneLevelAdapter

/-!
# Final assembly (non-strict)

Imports the adapter, hence `LocalCount.Level.Statements`, which is proved.
-/

noncomputable section

namespace LocalCount.L4

theorem local_count_via_one_level (L : LocalCount.Level.LatticeFacts) :
    ∃ C : ℝ, LocalCountBound C :=
  local_count_of_lattice L (oneLevel_holds L)

end LocalCount.L4
