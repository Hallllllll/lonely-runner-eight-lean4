-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Rows
import Campaign.P47.Join0022
import Cover43

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem grid : GridCloses 47 :=
  gridCloses_of_row_blocks (by decide) (by decide) mask pool 32 12 (by decide) (by decide)
    allRows early treeRoot

theorem remaining (cert : ∀ q ∈ primes.drop 4, GridCloses q) : Holds 7 := by
  apply Pilot43.holds_seven_of_remaining24
  intro q hq
  have h : q = 47 ∨ q ∈ primes.drop 4 := List.mem_cons.mp hq
  rcases h with rfl | h
  · exact grid
  · exact cert q h

#print axioms grid
#print axioms remaining

end LonelyRunner.Seven.Production.P47
