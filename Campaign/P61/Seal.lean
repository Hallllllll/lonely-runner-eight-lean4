-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Rows
import Campaign.P61.Join0020
import Campaign.P59.Seal

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem grid : GridCloses 61 :=
  gridCloses_of_row_blocks (by decide) (by decide) mask pool 32 16 (by decide) (by decide)
    allRows early treeRoot

theorem remaining (cert : ∀ q ∈ primes.drop 7, GridCloses q) : Holds 7 := by
  apply Production.P59.remaining
  intro q hq
  have h : q = 61 ∨ q ∈ primes.drop 7 := List.mem_cons.mp hq
  rcases h with rfl | h
  · exact grid
  · exact cert q h

#print axioms grid
#print axioms remaining

end LonelyRunner.Seven.Production.P61
