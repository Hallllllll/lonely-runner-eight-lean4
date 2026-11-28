-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point1 (k : Fin 32) : Point 71 := blockPoint 568 32 (by decide) 1 k

private theorem v1_71 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 71 ((point1 k).val%71)).testBit a.val = true → Good 71 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_142 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 142 ((point1 k).val%142)).testBit a.val = true → Good 71 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_284 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 284 ((point1 k).val%284)).testBit a.val = true → Good 71 a.val (point1 k).val := by
  unfold Good
  decide

private theorem v1_568 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 568 ((point1 k).val%568)).testBit a.val = true → Good 71 a.val (point1 k).val := by
  unfold Good
  decide

private theorem scale1 : ∀ k : Fin 32, ¬71 ∣ (point1 k).val → 8 ∣ (point1 k).val →
    ∃ c : Point 71, c.val%2 = 1 ∧ ¬71 ∣ c.val ∧ c.val*(point1 k).val%568 = 8 := by decide

private theorem domain1 : ∀ k : Fin 32, ¬71 ∣ (point1 k).val → (CoverTree.orient 71 (point1 k)).val%71 ∈ pool := by decide
private theorem parity1 : ∀ k : Fin 32, (CoverTree.orient 71 (point1 k)).val%2 = (point1 k).val%2 := by decide
private theorem undo1 : ∀ k : Fin 32, ∀ a : Fin 285, Good 71 a.val (CoverTree.orient 71 (point1 k)).val → Good 71 a.val (point1 k).val := by
  unfold Good
  decide

theorem block1 (k : Fin 32) : FactsAt 71 mask pool (blockPoint 568 32 (by decide) 1 k) := by
  refine ⟨?_,scale1 k,domain1 k,parity1 k,undo1 k⟩
  intro i hi
  interval_cases i
  · exact v1_71 k
  · exact v1_142 k
  · exact v1_284 k
  · exact v1_568 k

end LonelyRunner.Seven.Production.P71
