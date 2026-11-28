-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point2 (k : Fin 32) : Point 67 := blockPoint 536 32 (by decide) 2 k

private theorem v2_67 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 67 ((point2 k).val%67)).testBit a.val = true → Good 67 a.val (point2 k).val := by
  unfold Good
  decide

private theorem v2_134 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 134 ((point2 k).val%134)).testBit a.val = true → Good 67 a.val (point2 k).val := by
  unfold Good
  decide

private theorem v2_268 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 268 ((point2 k).val%268)).testBit a.val = true → Good 67 a.val (point2 k).val := by
  unfold Good
  decide

private theorem v2_536 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 536 ((point2 k).val%536)).testBit a.val = true → Good 67 a.val (point2 k).val := by
  unfold Good
  decide

private theorem scale2 : ∀ k : Fin 32, ¬67 ∣ (point2 k).val → 8 ∣ (point2 k).val →
    ∃ c : Point 67, c.val%2 = 1 ∧ ¬67 ∣ c.val ∧ c.val*(point2 k).val%536 = 8 := by decide

private theorem domain2 : ∀ k : Fin 32, ¬67 ∣ (point2 k).val → (CoverTree.orient 67 (point2 k)).val%67 ∈ pool := by decide
private theorem parity2 : ∀ k : Fin 32, (CoverTree.orient 67 (point2 k)).val%2 = (point2 k).val%2 := by decide
private theorem undo2 : ∀ k : Fin 32, ∀ a : Fin 269, Good 67 a.val (CoverTree.orient 67 (point2 k)).val → Good 67 a.val (point2 k).val := by
  unfold Good
  decide

theorem block2 (k : Fin 32) : FactsAt 67 mask pool (blockPoint 536 32 (by decide) 2 k) := by
  refine ⟨?_,scale2 k,domain2 k,parity2 k,undo2 k⟩
  intro i hi
  interval_cases i
  · exact v2_67 k
  · exact v2_134 k
  · exact v2_268 k
  · exact v2_536 k

end LonelyRunner.Seven.Production.P67
