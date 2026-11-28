-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Data

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point4 (k : Fin 32) : Point 53 := blockPoint 424 32 (by decide) 4 k

private theorem v4_53 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 53 ((point4 k).val%53)).testBit a.val = true → Good 53 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_106 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 106 ((point4 k).val%106)).testBit a.val = true → Good 53 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_212 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 212 ((point4 k).val%212)).testBit a.val = true → Good 53 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_424 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 424 ((point4 k).val%424)).testBit a.val = true → Good 53 a.val (point4 k).val := by
  unfold Good
  decide

private theorem scale4 : ∀ k : Fin 32, ¬53 ∣ (point4 k).val → 8 ∣ (point4 k).val →
    ∃ c : Point 53, c.val%2 = 1 ∧ ¬53 ∣ c.val ∧ c.val*(point4 k).val%424 = 8 := by decide

private theorem domain4 : ∀ k : Fin 32, ¬53 ∣ (point4 k).val → (CoverTree.orient 53 (point4 k)).val%53 ∈ pool := by decide
private theorem parity4 : ∀ k : Fin 32, (CoverTree.orient 53 (point4 k)).val%2 = (point4 k).val%2 := by decide
private theorem undo4 : ∀ k : Fin 32, ∀ a : Fin 213, Good 53 a.val (CoverTree.orient 53 (point4 k)).val → Good 53 a.val (point4 k).val := by
  unfold Good
  decide

theorem block4 (k : Fin 32) : FactsAt 53 mask pool (blockPoint 424 32 (by decide) 4 k) := by
  refine ⟨?_,scale4 k,domain4 k,parity4 k,undo4 k⟩
  intro i hi
  interval_cases i
  · exact v4_53 k
  · exact v4_106 k
  · exact v4_212 k
  · exact v4_424 k

end LonelyRunner.Seven.Production.P53
