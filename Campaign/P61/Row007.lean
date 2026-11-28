-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point7 (k : Fin 32) : Point 61 := blockPoint 488 32 (by decide) 7 k

private theorem v7_61 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 61 ((point7 k).val%61)).testBit a.val = true → Good 61 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_122 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 122 ((point7 k).val%122)).testBit a.val = true → Good 61 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_244 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 244 ((point7 k).val%244)).testBit a.val = true → Good 61 a.val (point7 k).val := by
  unfold Good
  decide

private theorem v7_488 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 488 ((point7 k).val%488)).testBit a.val = true → Good 61 a.val (point7 k).val := by
  unfold Good
  decide

private theorem scale7 : ∀ k : Fin 32, ¬61 ∣ (point7 k).val → 8 ∣ (point7 k).val →
    ∃ c : Point 61, c.val%2 = 1 ∧ ¬61 ∣ c.val ∧ c.val*(point7 k).val%488 = 8 := by decide

private theorem domain7 : ∀ k : Fin 32, ¬61 ∣ (point7 k).val → (CoverTree.orient 61 (point7 k)).val%61 ∈ pool := by decide
private theorem parity7 : ∀ k : Fin 32, (CoverTree.orient 61 (point7 k)).val%2 = (point7 k).val%2 := by decide
private theorem undo7 : ∀ k : Fin 32, ∀ a : Fin 245, Good 61 a.val (CoverTree.orient 61 (point7 k)).val → Good 61 a.val (point7 k).val := by
  unfold Good
  decide

theorem block7 (k : Fin 32) : FactsAt 61 mask pool (blockPoint 488 32 (by decide) 7 k) := by
  refine ⟨?_,scale7 k,domain7 k,parity7 k,undo7 k⟩
  intro i hi
  interval_cases i
  · exact v7_61 k
  · exact v7_122 k
  · exact v7_244 k
  · exact v7_488 k

end LonelyRunner.Seven.Production.P61
