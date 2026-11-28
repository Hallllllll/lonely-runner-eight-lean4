import ListBridge
import Conjectures.LonelinessFourSpeedGap

namespace LonelyRunner.UnrestrictedBase

theorem holds_four : Holds 4 :=
  holds_of_list_bound (by decide) Loneliness.CoordinateSubspace.four_speed_lonelyRunnerBound

#print axioms holds_four
end LonelyRunner.UnrestrictedBase
