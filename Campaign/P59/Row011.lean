-- SPDX-License-Identifier: Apache-2.0
import Campaign.P59.Data

namespace LonelyRunner.Seven.Production.P59
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point11 (k : Fin 32) : Point 59 := blockPoint 472 32 (by decide) 11 k

private theorem v11_59 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 59 ((point11 k).val%59)).testBit a.val = true → Good 59 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_118 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 118 ((point11 k).val%118)).testBit a.val = true → Good 59 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_236 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 236 ((point11 k).val%236)).testBit a.val = true → Good 59 a.val (point11 k).val := by
  unfold Good
  decide

private theorem v11_472 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 472 ((point11 k).val%472)).testBit a.val = true → Good 59 a.val (point11 k).val := by
  unfold Good
  decide

private theorem scale11 : ∀ k : Fin 32, ¬59 ∣ (point11 k).val → 8 ∣ (point11 k).val →
    ∃ c : Point 59, c.val%2 = 1 ∧ ¬59 ∣ c.val ∧ c.val*(point11 k).val%472 = 8 := by decide

private theorem domain11 : ∀ k : Fin 32, ¬59 ∣ (point11 k).val → (CoverTree.orient 59 (point11 k)).val%59 ∈ pool := by decide
private theorem parity11 : ∀ k : Fin 32, (CoverTree.orient 59 (point11 k)).val%2 = (point11 k).val%2 := by decide
private theorem undo11 : ∀ k : Fin 32, ∀ a : Fin 237, Good 59 a.val (CoverTree.orient 59 (point11 k)).val → Good 59 a.val (point11 k).val := by
  unfold Good
  decide

theorem block11 (k : Fin 32) : FactsAt 59 mask pool (blockPoint 472 32 (by decide) 11 k) := by
  refine ⟨?_,scale11 k,domain11 k,parity11 k,undo11 k⟩
  intro i hi
  interval_cases i
  · exact v11_59 k
  · exact v11_118 k
  · exact v11_236 k
  · exact v11_472 k

end LonelyRunner.Seven.Production.P59
