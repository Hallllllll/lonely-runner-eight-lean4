-- SPDX-License-Identifier: Apache-2.0
import Cover37Cases
import Read37

namespace LonelyRunner.Seven.Pilot37
open CoverTree

theorem prime37 : GridCloses 37 := by
  apply gridCloses_of_cover (by decide) (by decide) mask _ pool reader37 early checked
  intro i hi
  interval_cases i
  · exact table37
  · exact table74
  · exact table148
  · exact table296

/-- Only primes 43 through 163 in Rosenfeld's list still require certificates. -/
theorem holds_seven_of_remaining25 (cert : ∀ p ∈ primes.tail.tail, GridCloses p) : Holds 7 := by
  apply holds_seven_of_remaining_grids
  intro p hp
  rcases List.mem_cons.mp hp with rfl | mem
  · exact prime37
  · exact cert p mem

#print axioms prime37
#print axioms holds_seven_of_remaining25
end LonelyRunner.Seven.Pilot37
