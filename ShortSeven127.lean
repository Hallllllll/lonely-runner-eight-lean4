import EGMassSix
import SixExtraMass
import ExtraP13.Grid
import ExtraP23.Grid
import ExtraP29.Grid
import ExtraP41.Grid
import GuardP11.Grid
import GuardP19.Grid
import Campaign.P73.Seal
import C1.P79.Grid
import C1.P83.Grid
import C1.P89.Grid
import C1.P97.Grid
import C1.P101.Grid
import C1.P103.Grid
import C1.P107.Grid
import C1.P109.Grid
import C1.P113.Grid
import C1.P127.Grid

namespace LonelyRunner.Seven.Auxiliary

theorem prefix127_seven : Holds 7 := by
  apply EightGeometry.first20_with_six_small
    (six_extra_divisors GuardP11.grid ExtraP13.grid GuardP19.grid
      ExtraP23.grid ExtraP29.grid ExtraP41.grid)
  intro q mem
  change q ∈ ([31,37,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127] : List ℕ) at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · intro w
    exact prime31 (fun i => (w i).val)
  · exact Pilot37.prime37
  · exact Pilot43.prime43
  · exact Production.P47.grid
  · exact Production.P53.grid
  · exact Production.P59.grid
  · exact Production.P61.grid
  · exact Production.P67.grid
  · exact Production.P71.grid
  · exact Production.P73.grid
  · exact Fast.P79.grid
  · exact Fast.P83.grid
  · exact Fast.P89.grid
  · exact Fast.P97.grid
  · exact Fast.P101.grid
  · exact Fast.P103.grid
  · exact Fast.P107.grid
  · exact Fast.P109.grid
  · exact Fast.P113.grid
  · exact Fast.P127.grid

#print axioms prefix127_seven
end LonelyRunner.Seven.Auxiliary
