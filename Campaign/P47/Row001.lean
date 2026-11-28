-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point1 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 1 k

private theorem v1_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point1 k).val%47)).testBit a.val = true → Good 47 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point1 k).val%94)).testBit a.val = true → Good 47 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point1 k).val%188)).testBit a.val = true → Good 47 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point1 k).val%376)).testBit a.val = true → Good 47 a.val (point1 k).val := by
  unfold Good
  decide

private theorem scale1 : ∀ k : Fin 32, ¬47 ∣ (point1 k).val → 8 ∣ (point1 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point1 k).val%376 = 8 := by decide

private theorem domain1 : ∀ k : Fin 32, ¬47 ∣ (point1 k).val → (CoverTree.orient 47 (point1 k)).val%47 ∈ pool := by decide
private theorem parity1 : ∀ k : Fin 32, (CoverTree.orient 47 (point1 k)).val%2 = (point1 k).val%2 := by decide
private theorem undo1 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point1 k)).val → Good 47 a.val (point1 k).val := by
  unfold Good
  decide

theorem block1 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 1 k) := by
  refine ⟨?_,scale1 k,domain1 k,parity1 k,undo1 k⟩
  intro i hi
  interval_cases i
  · exact v1_47 k
  · exact v1_94 k
  · exact v1_188 k
  · exact v1_376 k

end LonelyRunner.Seven.Production.P47
