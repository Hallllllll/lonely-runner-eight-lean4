-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Rows
import Campaign.P71.Join0023
import Campaign.P67.Seal

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem grid : GridCloses 71 :=
  gridCloses_of_row_blocks (by decide) (by decide) mask pool 32 18 (by decide) (by decide)
    allRows early treeRoot

theorem remaining (cert : ∀ q ∈ primes.drop 9, GridCloses q) : Holds 7 := by
  apply Production.P67.remaining
  intro q hq
  have h : q = 71 ∨ q ∈ primes.drop 9 := List.mem_cons.mp hq
  rcases h with rfl | h
  · exact grid
  · exact cert q h

#print axioms grid
#print axioms remaining

end LonelyRunner.Seven.Production.P71
