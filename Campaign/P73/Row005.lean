-- SPDX-License-Identifier: Apache-2.0
import Campaign.P73.Data

namespace LonelyRunner.Seven.Production.P73
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point5 (k : Fin 32) : Point 73 := blockPoint 584 32 (by decide) 5 k

private theorem v5_73 : ∀ k : Fin 32, ∀ a : Fin 293, (mask 73 ((point5 k).val%73)).testBit a.val = true → Good 73 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_146 : ∀ k : Fin 32, ∀ a : Fin 293, (mask 146 ((point5 k).val%146)).testBit a.val = true → Good 73 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_292 : ∀ k : Fin 32, ∀ a : Fin 293, (mask 292 ((point5 k).val%292)).testBit a.val = true → Good 73 a.val (point5 k).val := by
  unfold Good
  decide

private theorem v5_584 : ∀ k : Fin 32, ∀ a : Fin 293, (mask 584 ((point5 k).val%584)).testBit a.val = true → Good 73 a.val (point5 k).val := by
  unfold Good
  decide

private theorem scale5 : ∀ k : Fin 32, ¬73 ∣ (point5 k).val → 8 ∣ (point5 k).val →
    ∃ c : Point 73, c.val%2 = 1 ∧ ¬73 ∣ c.val ∧ c.val*(point5 k).val%584 = 8 := by decide

private theorem domain5 : ∀ k : Fin 32, ¬73 ∣ (point5 k).val → (CoverTree.orient 73 (point5 k)).val%73 ∈ pool := by decide
private theorem parity5 : ∀ k : Fin 32, (CoverTree.orient 73 (point5 k)).val%2 = (point5 k).val%2 := by decide
private theorem undo5 : ∀ k : Fin 32, ∀ a : Fin 293, Good 73 a.val (CoverTree.orient 73 (point5 k)).val → Good 73 a.val (point5 k).val := by
  unfold Good
  decide

theorem block5 (k : Fin 32) : FactsAt 73 mask pool (blockPoint 584 32 (by decide) 5 k) := by
  refine ⟨?_,scale5 k,domain5 k,parity5 k,undo5 k⟩
  intro i hi
  interval_cases i
  · exact v5_73 k
  · exact v5_146 k
  · exact v5_292 k
  · exact v5_584 k

end LonelyRunner.Seven.Production.P73
