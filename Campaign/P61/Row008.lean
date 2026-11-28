-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point8 (k : Fin 32) : Point 61 := blockPoint 488 32 (by decide) 8 k

private theorem v8_61 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 61 ((point8 k).val%61)).testBit a.val = true → Good 61 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_122 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 122 ((point8 k).val%122)).testBit a.val = true → Good 61 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_244 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 244 ((point8 k).val%244)).testBit a.val = true → Good 61 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_488 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 488 ((point8 k).val%488)).testBit a.val = true → Good 61 a.val (point8 k).val := by
  unfold Good
  decide

private theorem scale8 : ∀ k : Fin 32, ¬61 ∣ (point8 k).val → 8 ∣ (point8 k).val →
    ∃ c : Point 61, c.val%2 = 1 ∧ ¬61 ∣ c.val ∧ c.val*(point8 k).val%488 = 8 := by decide

private theorem domain8 : ∀ k : Fin 32, ¬61 ∣ (point8 k).val → (CoverTree.orient 61 (point8 k)).val%61 ∈ pool := by decide
private theorem parity8 : ∀ k : Fin 32, (CoverTree.orient 61 (point8 k)).val%2 = (point8 k).val%2 := by decide
private theorem undo8 : ∀ k : Fin 32, ∀ a : Fin 245, Good 61 a.val (CoverTree.orient 61 (point8 k)).val → Good 61 a.val (point8 k).val := by
  unfold Good
  decide

theorem block8 (k : Fin 32) : FactsAt 61 mask pool (blockPoint 488 32 (by decide) 8 k) := by
  refine ⟨?_,scale8 k,domain8 k,parity8 k,undo8 k⟩
  intro i hi
  interval_cases i
  · exact v8_61 k
  · exact v8_122 k
  · exact v8_244 k
  · exact v8_488 k

end LonelyRunner.Seven.Production.P61
