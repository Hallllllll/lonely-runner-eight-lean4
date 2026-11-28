-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Data

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point7 (k : Fin 32) : Point 53 := blockPoint 424 32 (by decide) 7 k

private theorem v7_53 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 53 ((point7 k).val%53)).testBit a.val = true → Good 53 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_106 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 106 ((point7 k).val%106)).testBit a.val = true → Good 53 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_212 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 212 ((point7 k).val%212)).testBit a.val = true → Good 53 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_424 : ∀ k : Fin 32, ∀ a : Fin 213, (mask 424 ((point7 k).val%424)).testBit a.val = true → Good 53 a.val (point7 k).val := by
  unfold Good
  decide

private theorem scale7 : ∀ k : Fin 32, ¬53 ∣ (point7 k).val → 8 ∣ (point7 k).val →
    ∃ c : Point 53, c.val%2 = 1 ∧ ¬53 ∣ c.val ∧ c.val*(point7 k).val%424 = 8 := by decide

private theorem domain7 : ∀ k : Fin 32, ¬53 ∣ (point7 k).val → (CoverTree.orient 53 (point7 k)).val%53 ∈ pool := by decide
private theorem parity7 : ∀ k : Fin 32, (CoverTree.orient 53 (point7 k)).val%2 = (point7 k).val%2 := by decide
private theorem undo7 : ∀ k : Fin 32, ∀ a : Fin 213, Good 53 a.val (CoverTree.orient 53 (point7 k)).val → Good 53 a.val (point7 k).val := by
  unfold Good
  decide

theorem block7 (k : Fin 32) : FactsAt 53 mask pool (blockPoint 424 32 (by decide) 7 k) := by
  refine ⟨?_,scale7 k,domain7 k,parity7 k,undo7 k⟩
  intro i hi
  interval_cases i
  · exact v7_53 k
  · exact v7_106 k
  · exact v7_212 k
  · exact v7_424 k

end LonelyRunner.Seven.Production.P53
