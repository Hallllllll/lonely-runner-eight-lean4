-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Rows
import Campaign.P53.Join0018
import Campaign.P47.Seal

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem grid : GridCloses 53 :=
  gridCloses_of_row_blocks (by decide) (by decide) mask pool 32 14 (by decide) (by decide)
    allRows early treeRoot

theorem remaining (cert : ∀ q ∈ primes.drop 5, GridCloses q) : Holds 7 := by
  apply Production.P47.remaining
  intro q hq
  have h : q = 53 ∨ q ∈ primes.drop 5 := List.mem_cons.mp hq
  rcases h with rfl | h
  · exact grid
  · exact cert q h

#print axioms grid
#print axioms remaining

end LonelyRunner.Seven.Production.P53
