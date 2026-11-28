-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point4 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 4 k

private theorem v4_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point4 k).val%47)).testBit a.val = true → Good 47 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point4 k).val%94)).testBit a.val = true → Good 47 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point4 k).val%188)).testBit a.val = true → Good 47 a.val (point4 k).val := by
  unfold Good
  decide

private theorem v4_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point4 k).val%376)).testBit a.val = true → Good 47 a.val (point4 k).val := by
  unfold Good
  decide

private theorem scale4 : ∀ k : Fin 32, ¬47 ∣ (point4 k).val → 8 ∣ (point4 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point4 k).val%376 = 8 := by decide

private theorem domain4 : ∀ k : Fin 32, ¬47 ∣ (point4 k).val → (CoverTree.orient 47 (point4 k)).val%47 ∈ pool := by decide
private theorem parity4 : ∀ k : Fin 32, (CoverTree.orient 47 (point4 k)).val%2 = (point4 k).val%2 := by decide
private theorem undo4 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point4 k)).val → Good 47 a.val (point4 k).val := by
  unfold Good
  decide

theorem block4 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 4 k) := by
  refine ⟨?_,scale4 k,domain4 k,parity4 k,undo4 k⟩
  intro i hi
  interval_cases i
  · exact v4_47 k
  · exact v4_94 k
  · exact v4_188 k
  · exact v4_376 k

end LonelyRunner.Seven.Production.P47
