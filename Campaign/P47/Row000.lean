-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point0 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 0 k

private theorem v0_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point0 k).val%47)).testBit a.val = true → Good 47 a.val (point0 k).val := by
  unfold Good
  decide

private theorem v0_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point0 k).val%94)).testBit a.val = true → Good 47 a.val (point0 k).val := by
  unfold Good
  decide

private theorem v0_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point0 k).val%188)).testBit a.val = true → Good 47 a.val (point0 k).val := by
  unfold Good
  decide

private theorem v0_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point0 k).val%376)).testBit a.val = true → Good 47 a.val (point0 k).val := by
  unfold Good
  decide

private theorem scale0 : ∀ k : Fin 32, ¬47 ∣ (point0 k).val → 8 ∣ (point0 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point0 k).val%376 = 8 := by decide

private theorem domain0 : ∀ k : Fin 32, ¬47 ∣ (point0 k).val → (CoverTree.orient 47 (point0 k)).val%47 ∈ pool := by decide
private theorem parity0 : ∀ k : Fin 32, (CoverTree.orient 47 (point0 k)).val%2 = (point0 k).val%2 := by decide
private theorem undo0 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point0 k)).val → Good 47 a.val (point0 k).val := by
  unfold Good
  decide

theorem block0 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 0 k) := by
  refine ⟨?_,scale0 k,domain0 k,parity0 k,undo0 k⟩
  intro i hi
  interval_cases i
  · exact v0_47 k
  · exact v0_94 k
  · exact v0_188 k
  · exact v0_376 k

end LonelyRunner.Seven.Production.P47
