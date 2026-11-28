-- SPDX-License-Identifier: Apache-2.0
import Campaign.P59.Data

namespace LonelyRunner.Seven.Production.P59
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point13 (k : Fin 32) : Point 59 := blockPoint 472 32 (by decide) 13 k

private theorem v13_59 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 59 ((point13 k).val%59)).testBit a.val = true → Good 59 a.val (point13 k).val := by
  unfold Good
  decide

private theorem v13_118 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 118 ((point13 k).val%118)).testBit a.val = true → Good 59 a.val (point13 k).val := by
  unfold Good
  decide

private theorem v13_236 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 236 ((point13 k).val%236)).testBit a.val = true → Good 59 a.val (point13 k).val := by
  unfold Good
  decide

private theorem v13_472 : ∀ k : Fin 32, ∀ a : Fin 237, (mask 472 ((point13 k).val%472)).testBit a.val = true → Good 59 a.val (point13 k).val := by
  unfold Good
  decide

private theorem scale13 : ∀ k : Fin 32, ¬59 ∣ (point13 k).val → 8 ∣ (point13 k).val →
    ∃ c : Point 59, c.val%2 = 1 ∧ ¬59 ∣ c.val ∧ c.val*(point13 k).val%472 = 8 := by decide

private theorem domain13 : ∀ k : Fin 32, ¬59 ∣ (point13 k).val → (CoverTree.orient 59 (point13 k)).val%59 ∈ pool := by decide
private theorem parity13 : ∀ k : Fin 32, (CoverTree.orient 59 (point13 k)).val%2 = (point13 k).val%2 := by decide
private theorem undo13 : ∀ k : Fin 32, ∀ a : Fin 237, Good 59 a.val (CoverTree.orient 59 (point13 k)).val → Good 59 a.val (point13 k).val := by
  unfold Good
  decide

theorem block13 (k : Fin 32) : FactsAt 59 mask pool (blockPoint 472 32 (by decide) 13 k) := by
  refine ⟨?_,scale13 k,domain13 k,parity13 k,undo13 k⟩
  intro i hi
  interval_cases i
  · exact v13_59 k
  · exact v13_118 k
  · exact v13_236 k
  · exact v13_472 k

end LonelyRunner.Seven.Production.P59
