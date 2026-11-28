-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point15 (k : Fin 32) : Point 67 := blockPoint 536 32 (by decide) 15 k

private theorem v15_67 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 67 ((point15 k).val%67)).testBit a.val = true → Good 67 a.val (point15 k).val := by
  unfold Good
  decide

private theorem v15_134 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 134 ((point15 k).val%134)).testBit a.val = true → Good 67 a.val (point15 k).val := by
  unfold Good
  decide

private theorem v15_268 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 268 ((point15 k).val%268)).testBit a.val = true → Good 67 a.val (point15 k).val := by
  unfold Good
  decide

private theorem v15_536 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 536 ((point15 k).val%536)).testBit a.val = true → Good 67 a.val (point15 k).val := by
  unfold Good
  decide

private theorem scale15 : ∀ k : Fin 32, ¬67 ∣ (point15 k).val → 8 ∣ (point15 k).val →
    ∃ c : Point 67, c.val%2 = 1 ∧ ¬67 ∣ c.val ∧ c.val*(point15 k).val%536 = 8 := by decide

private theorem domain15 : ∀ k : Fin 32, ¬67 ∣ (point15 k).val → (CoverTree.orient 67 (point15 k)).val%67 ∈ pool := by decide
private theorem parity15 : ∀ k : Fin 32, (CoverTree.orient 67 (point15 k)).val%2 = (point15 k).val%2 := by decide
private theorem undo15 : ∀ k : Fin 32, ∀ a : Fin 269, Good 67 a.val (CoverTree.orient 67 (point15 k)).val → Good 67 a.val (point15 k).val := by
  unfold Good
  decide

theorem block15 (k : Fin 32) : FactsAt 67 mask pool (blockPoint 536 32 (by decide) 15 k) := by
  refine ⟨?_,scale15 k,domain15 k,parity15 k,undo15 k⟩
  intro i hi
  interval_cases i
  · exact v15_67 k
  · exact v15_134 k
  · exact v15_268 k
  · exact v15_536 k

end LonelyRunner.Seven.Production.P67
