import BaseFour
import Conjectures.LonelinessFiveSpeedBound

namespace LonelyRunner.UnrestrictedBase
theorem holds_five : Holds 5 :=
  holds_of_list_bound (by decide) Loneliness.Renault.five_speed_lonelyRunnerBound

#print axioms holds_five
end LonelyRunner.UnrestrictedBase
