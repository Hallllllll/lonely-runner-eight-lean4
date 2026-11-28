-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point11 (k : Fin 32) : Point 61 := blockPoint 488 32 (by decide) 11 k

private theorem v11_61 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 61 ((point11 k).val%61)).testBit a.val = true → Good 61 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_122 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 122 ((point11 k).val%122)).testBit a.val = true → Good 61 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_244 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 244 ((point11 k).val%244)).testBit a.val = true → Good 61 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_488 : ∀ k : Fin 32, ∀ a : Fin 245, (mask 488 ((point11 k).val%488)).testBit a.val = true → Good 61 a.val (point11 k).val := by
  unfold Good
  decide

private theorem scale11 : ∀ k : Fin 32, ¬61 ∣ (point11 k).val → 8 ∣ (point11 k).val →
    ∃ c : Point 61, c.val%2 = 1 ∧ ¬61 ∣ c.val ∧ c.val*(point11 k).val%488 = 8 := by decide

private theorem domain11 : ∀ k : Fin 32, ¬61 ∣ (point11 k).val → (CoverTree.orient 61 (point11 k)).val%61 ∈ pool := by decide
private theorem parity11 : ∀ k : Fin 32, (CoverTree.orient 61 (point11 k)).val%2 = (point11 k).val%2 := by decide
private theorem undo11 : ∀ k : Fin 32, ∀ a : Fin 245, Good 61 a.val (CoverTree.orient 61 (point11 k)).val → Good 61 a.val (point11 k).val := by
  unfold Good
  decide

theorem block11 (k : Fin 32) : FactsAt 61 mask pool (blockPoint 488 32 (by decide) 11 k) := by
  refine ⟨?_,scale11 k,domain11 k,parity11 k,undo11 k⟩
  intro i hi
  interval_cases i
  · exact v11_61 k
  · exact v11_122 k
  · exact v11_244 k
  · exact v11_488 k

end LonelyRunner.Seven.Production.P61
