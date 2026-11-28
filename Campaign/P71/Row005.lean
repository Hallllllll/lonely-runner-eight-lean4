-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point5 (k : Fin 32) : Point 71 := blockPoint 568 32 (by decide) 5 k

private theorem v5_71 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 71 ((point5 k).val%71)).testBit a.val = true → Good 71 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_142 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 142 ((point5 k).val%142)).testBit a.val = true → Good 71 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_284 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 284 ((point5 k).val%284)).testBit a.val = true → Good 71 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_568 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 568 ((point5 k).val%568)).testBit a.val = true → Good 71 a.val (point5 k).val := by
  unfold Good
  decide

private theorem scale5 : ∀ k : Fin 32, ¬71 ∣ (point5 k).val → 8 ∣ (point5 k).val →
    ∃ c : Point 71, c.val%2 = 1 ∧ ¬71 ∣ c.val ∧ c.val*(point5 k).val%568 = 8 := by decide

private theorem domain5 : ∀ k : Fin 32, ¬71 ∣ (point5 k).val → (CoverTree.orient 71 (point5 k)).val%71 ∈ pool := by decide
private theorem parity5 : ∀ k : Fin 32, (CoverTree.orient 71 (point5 k)).val%2 = (point5 k).val%2 := by decide
private theorem undo5 : ∀ k : Fin 32, ∀ a : Fin 285, Good 71 a.val (CoverTree.orient 71 (point5 k)).val → Good 71 a.val (point5 k).val := by
  unfold Good
  decide

theorem block5 (k : Fin 32) : FactsAt 71 mask pool (blockPoint 568 32 (by decide) 5 k) := by
  refine ⟨?_,scale5 k,domain5 k,parity5 k,undo5 k⟩
  intro i hi
  interval_cases i
  · exact v5_71 k
  · exact v5_142 k
  · exact v5_284 k
  · exact v5_568 k

end LonelyRunner.Seven.Production.P71
