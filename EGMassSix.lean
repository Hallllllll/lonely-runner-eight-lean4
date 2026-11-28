import EGMass

namespace LonelyRunner.EightGeometry
open Seven

/-- With the six auxiliary prime divisors, the original prefix through 127 suffices. -/
theorem first20_with_six_small
    (extra : ExtraDivisor (11 * 13 * 19 * 23 * 29 * 41))
    (grids : ∀ p ∈ primes.take 20, GridCloses p) : Holds 7 :=
  of_mass_with_shape _ _ (by decide) extra (by decide) grids

/-- The prefix ending at 113 falls short of the same geometric mass threshold. -/
theorem first19_six_small_mass_short :
    (16 * 7^6) * (840 :: (11 * 13 * 19 * 23 * 29 * 41) :: primes.take 19).foldr Nat.lcm 1
      < 33554432^7 := by decide

#print axioms first20_with_six_small
#print axioms first19_six_small_mass_short
end LonelyRunner.EightGeometry
