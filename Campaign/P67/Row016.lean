-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point16 (k : Fin 32) : Point 67 := blockPoint 536 32 (by decide) 16 k

private theorem v16_67 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 67 ((point16 k).val%67)).testBit a.val = true → Good 67 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_134 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 134 ((point16 k).val%134)).testBit a.val = true → Good 67 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_268 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 268 ((point16 k).val%268)).testBit a.val = true → Good 67 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_536 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 536 ((point16 k).val%536)).testBit a.val = true → Good 67 a.val (point16 k).val := by
  unfold Good
  decide

private theorem scale16 : ∀ k : Fin 32, ¬67 ∣ (point16 k).val → 8 ∣ (point16 k).val →
    ∃ c : Point 67, c.val%2 = 1 ∧ ¬67 ∣ c.val ∧ c.val*(point16 k).val%536 = 8 := by decide

private theorem domain16 : ∀ k : Fin 32, ¬67 ∣ (point16 k).val → (CoverTree.orient 67 (point16 k)).val%67 ∈ pool := by decide
private theorem parity16 : ∀ k : Fin 32, (CoverTree.orient 67 (point16 k)).val%2 = (point16 k).val%2 := by decide
private theorem undo16 : ∀ k : Fin 32, ∀ a : Fin 269, Good 67 a.val (CoverTree.orient 67 (point16 k)).val → Good 67 a.val (point16 k).val := by
  unfold Good
  decide

theorem block16 (k : Fin 32) : FactsAt 67 mask pool (blockPoint 536 32 (by decide) 16 k) := by
  refine ⟨?_,scale16 k,domain16 k,parity16 k,undo16 k⟩
  intro i hi
  interval_cases i
  · exact v16_67 k
  · exact v16_134 k
  · exact v16_268 k
  · exact v16_536 k

end LonelyRunner.Seven.Production.P67
