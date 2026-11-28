-- SPDX-License-Identifier: Apache-2.0
import Cover37
import Cover43Cases
import Read43

namespace LonelyRunner.Seven.Pilot43
open CoverTree

theorem prime43 : GridCloses 43 := by
  apply gridCloses_of_cover (by decide) (by decide) mask _ pool reader43 early checked
  intro i hi
  interval_cases i
  · exact table43
  · exact table86
  · exact table172
  · exact table344

theorem holds_seven_of_remaining24 (cert : ∀ p ∈ primes.tail.tail.tail, GridCloses p) : Holds 7 := by
  apply Pilot37.holds_seven_of_remaining25
  intro p hp
  rcases List.mem_cons.mp hp with rfl | mem
  · exact prime43
  · exact cert p mem

#print axioms prime43
#print axioms holds_seven_of_remaining24
end LonelyRunner.Seven.Pilot43
