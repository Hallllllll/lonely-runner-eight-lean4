-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point9 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 9 k

private theorem v9_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point9 k).val%47)).testBit a.val = true → Good 47 a.val (point9 k).val := by
  unfold Good
  decide

private theorem v9_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point9 k).val%94)).testBit a.val = true → Good 47 a.val (point9 k).val := by
  unfold Good
  decide

private theorem v9_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point9 k).val%188)).testBit a.val = true → Good 47 a.val (point9 k).val := by
  unfold Good
  decide

private theorem v9_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point9 k).val%376)).testBit a.val = true → Good 47 a.val (point9 k).val := by
  unfold Good
  decide

private theorem scale9 : ∀ k : Fin 32, ¬47 ∣ (point9 k).val → 8 ∣ (point9 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point9 k).val%376 = 8 := by decide

private theorem domain9 : ∀ k : Fin 32, ¬47 ∣ (point9 k).val → (CoverTree.orient 47 (point9 k)).val%47 ∈ pool := by decide
private theorem parity9 : ∀ k : Fin 32, (CoverTree.orient 47 (point9 k)).val%2 = (point9 k).val%2 := by decide
private theorem undo9 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point9 k)).val → Good 47 a.val (point9 k).val := by
  unfold Good
  decide

theorem block9 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 9 k) := by
  refine ⟨?_,scale9 k,domain9 k,parity9 k,undo9 k⟩
  intro i hi
  interval_cases i
  · exact v9_47 k
  · exact v9_94 k
  · exact v9_188 k
  · exact v9_376 k

end LonelyRunner.Seven.Production.P47
