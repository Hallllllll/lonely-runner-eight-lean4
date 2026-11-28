-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point10 (k : Fin 32) : Point 71 := blockPoint 568 32 (by decide) 10 k

private theorem v10_71 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 71 ((point10 k).val%71)).testBit a.val = true → Good 71 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_142 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 142 ((point10 k).val%142)).testBit a.val = true → Good 71 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_284 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 284 ((point10 k).val%284)).testBit a.val = true → Good 71 a.val (point10 k).val := by
  unfold Good
  decide

private theorem v10_568 : ∀ k : Fin 32, ∀ a : Fin 285, (mask 568 ((point10 k).val%568)).testBit a.val = true → Good 71 a.val (point10 k).val := by
  unfold Good
  decide

private theorem scale10 : ∀ k : Fin 32, ¬71 ∣ (point10 k).val → 8 ∣ (point10 k).val →
    ∃ c : Point 71, c.val%2 = 1 ∧ ¬71 ∣ c.val ∧ c.val*(point10 k).val%568 = 8 := by decide

private theorem domain10 : ∀ k : Fin 32, ¬71 ∣ (point10 k).val → (CoverTree.orient 71 (point10 k)).val%71 ∈ pool := by decide
private theorem parity10 : ∀ k : Fin 32, (CoverTree.orient 71 (point10 k)).val%2 = (point10 k).val%2 := by decide
private theorem undo10 : ∀ k : Fin 32, ∀ a : Fin 285, Good 71 a.val (CoverTree.orient 71 (point10 k)).val → Good 71 a.val (point10 k).val := by
  unfold Good
  decide

theorem block10 (k : Fin 32) : FactsAt 71 mask pool (blockPoint 568 32 (by decide) 10 k) := by
  refine ⟨?_,scale10 k,domain10 k,parity10 k,undo10 k⟩
  intro i hi
  interval_cases i
  · exact v10_71 k
  · exact v10_142 k
  · exact v10_284 k
  · exact v10_568 k

end LonelyRunner.Seven.Production.P71
