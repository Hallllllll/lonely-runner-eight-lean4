-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point16 (k : Fin 32) : Point 71 := blockPoint 568 32 (by decide) 16 k

private theorem v16_71 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 71 ((point16 k).val%71)).testBit a.val = true → Good 71 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_142 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 142 ((point16 k).val%142)).testBit a.val = true → Good 71 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_284 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 284 ((point16 k).val%284)).testBit a.val = true → Good 71 a.val (point16 k).val := by
  unfold Good
  decide

private theorem v16_568 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 568 ((point16 k).val%568)).testBit a.val = true → Good 71 a.val (point16 k).val := by
  unfold Good
  decide

private theorem scale16 : ∀ k : Fin 32, ¬71 ∣ (point16 k).val → 8 ∣ (point16 k).val →
    ∃ c : Point 71, c.val%2 = 1 ∧ ¬71 ∣ c.val ∧ c.val*(point16 k).val%568 = 8 := by decide

private theorem domain16 : ∀ k : Fin 32, ¬71 ∣ (point16 k).val → (CoverTree.orient 71 (point16 k)).val%71 ∈ pool := by decide
private theorem parity16 : ∀ k : Fin 32, (CoverTree.orient 71 (point16 k)).val%2 = (point16 k).val%2 := by decide
private theorem undo16 : ∀ k : Fin 32, ∀ a : Fin 285, Good 71 a.val (CoverTree.orient 71 (point16 k)).val → Good 71 a.val (point16 k).val := by
  unfold Good
  decide

theorem block16 (k : Fin 32) : FactsAt 71 mask pool (blockPoint 568 32 (by decide) 16 k) := by
  refine ⟨?_,scale16 k,domain16 k,parity16 k,undo16 k⟩
  intro i hi
  interval_cases i
  · exact v16_71 k
  · exact v16_142 k
  · exact v16_284 k
  · exact v16_568 k

end LonelyRunner.Seven.Production.P71
