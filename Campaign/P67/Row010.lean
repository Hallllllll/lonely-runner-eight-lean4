-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point10 (k : Fin 32) : Point 67 := blockPoint 536 32 (by decide) 10 k

private theorem v10_67 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 67 ((point10 k).val%67)).testBit a.val = true → Good 67 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_134 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 134 ((point10 k).val%134)).testBit a.val = true → Good 67 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_268 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 268 ((point10 k).val%268)).testBit a.val = true → Good 67 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_536 : ∀ k : Fin 32, ∀ a : Fin 269, (mask 536 ((point10 k).val%536)).testBit a.val = true → Good 67 a.val (point10 k).val := by
  unfold Good
  decide

private theorem scale10 : ∀ k : Fin 32, ¬67 ∣ (point10 k).val → 8 ∣ (point10 k).val →
    ∃ c : Point 67, c.val%2 = 1 ∧ ¬67 ∣ c.val ∧ c.val*(point10 k).val%536 = 8 := by decide

private theorem domain10 : ∀ k : Fin 32, ¬67 ∣ (point10 k).val → (CoverTree.orient 67 (point10 k)).val%67 ∈ pool := by decide
private theorem parity10 : ∀ k : Fin 32, (CoverTree.orient 67 (point10 k)).val%2 = (point10 k).val%2 := by decide
private theorem undo10 : ∀ k : Fin 32, ∀ a : Fin 269, Good 67 a.val (CoverTree.orient 67 (point10 k)).val → Good 67 a.val (point10 k).val := by
  unfold Good
  decide

theorem block10 (k : Fin 32) : FactsAt 67 mask pool (blockPoint 536 32 (by decide) 10 k) := by
  refine ⟨?_,scale10 k,domain10 k,parity10 k,undo10 k⟩
  intro i hi
  interval_cases i
  · exact v10_67 k
  · exact v10_134 k
  · exact v10_268 k
  · exact v10_536 k

end LonelyRunner.Seven.Production.P67
