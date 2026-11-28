-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point10 (k : Fin 32) : Point 61 := blockPoint 488 32 (by decide) 10 k

private theorem v10_61 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 61 ((point10 k).val%61)).testBit a.val = true → Good 61 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_122 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 122 ((point10 k).val%122)).testBit a.val = true → Good 61 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_244 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 244 ((point10 k).val%244)).testBit a.val = true → Good 61 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_488 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 488 ((point10 k).val%488)).testBit a.val = true → Good 61 a.val (point10 k).val := by
  unfold Good
  decide

private theorem scale10 : ∀ k : Fin 32, ¬61 ∣ (point10 k).val → 8 ∣ (point10 k).val →
    ∃ c : Point 61, c.val%2 = 1 ∧ ¬61 ∣ c.val ∧ c.val*(point10 k).val%488 = 8 := by decide

private theorem domain10 : ∀ k : Fin 32, ¬61 ∣ (point10 k).val → (CoverTree.orient 61 (point10 k)).val%61 ∈ pool := by decide
private theorem parity10 : ∀ k : Fin 32, (CoverTree.orient 61 (point10 k)).val%2 = (point10 k).val%2 := by decide
private theorem undo10 : ∀ k : Fin 32, ∀ a : Fin 245, Good 61 a.val (CoverTree.orient 61 (point10 k)).val → Good 61 a.val (point10 k).val := by
  unfold Good
  decide

theorem block10 (k : Fin 32) : FactsAt 61 mask pool (blockPoint 488 32 (by decide) 10 k) := by
  refine ⟨?_,scale10 k,domain10 k,parity10 k,undo10 k⟩
  intro i hi
  interval_cases i
  · exact v10_61 k
  · exact v10_122 k
  · exact v10_244 k
  · exact v10_488 k

end LonelyRunner.Seven.Production.P61
