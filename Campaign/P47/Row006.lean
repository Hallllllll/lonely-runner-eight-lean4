-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point6 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 6 k

private theorem v6_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point6 k).val%47)).testBit a.val = true → Good 47 a.val (point6 k).val := by
  unfold Good
  decide

private theorem v6_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point6 k).val%94)).testBit a.val = true → Good 47 a.val (point6 k).val := by
  unfold Good
  decide

private theorem v6_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point6 k).val%188)).testBit a.val = true → Good 47 a.val (point6 k).val := by
  unfold Good
  decide

private theorem v6_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point6 k).val%376)).testBit a.val = true → Good 47 a.val (point6 k).val := by
  unfold Good
  decide

private theorem scale6 : ∀ k : Fin 32, ¬47 ∣ (point6 k).val → 8 ∣ (point6 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point6 k).val%376 = 8 := by decide

private theorem domain6 : ∀ k : Fin 32, ¬47 ∣ (point6 k).val → (CoverTree.orient 47 (point6 k)).val%47 ∈ pool := by decide
private theorem parity6 : ∀ k : Fin 32, (CoverTree.orient 47 (point6 k)).val%2 = (point6 k).val%2 := by decide
private theorem undo6 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point6 k)).val → Good 47 a.val (point6 k).val := by
  unfold Good
  decide

theorem block6 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 6 k) := by
  refine ⟨?_,scale6 k,domain6 k,parity6 k,undo6 k⟩
  intro i hi
  interval_cases i
  · exact v6_47 k
  · exact v6_94 k
  · exact v6_188 k
  · exact v6_376 k

end LonelyRunner.Seven.Production.P47
