-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

private def point8 (k : Fin 32) : Point 47 := blockPoint 376 32 (by decide) 8 k

private theorem v8_47 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 47 ((point8 k).val%47)).testBit a.val = true → Good 47 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_94 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 94 ((point8 k).val%94)).testBit a.val = true → Good 47 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_188 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 188 ((point8 k).val%188)).testBit a.val = true → Good 47 a.val (point8 k).val := by
  unfold Good
  decide

private theorem v8_376 : ∀ k : Fin 32, ∀ a : Fin 189, (mask 376 ((point8 k).val%376)).testBit a.val = true → Good 47 a.val (point8 k).val := by
  unfold Good
  decide

private theorem scale8 : ∀ k : Fin 32, ¬47 ∣ (point8 k).val → 8 ∣ (point8 k).val →
    ∃ c : Point 47, c.val%2 = 1 ∧ ¬47 ∣ c.val ∧ c.val*(point8 k).val%376 = 8 := by decide

private theorem domain8 : ∀ k : Fin 32, ¬47 ∣ (point8 k).val → (CoverTree.orient 47 (point8 k)).val%47 ∈ pool := by decide
private theorem parity8 : ∀ k : Fin 32, (CoverTree.orient 47 (point8 k)).val%2 = (point8 k).val%2 := by decide
private theorem undo8 : ∀ k : Fin 32, ∀ a : Fin 189, Good 47 a.val (CoverTree.orient 47 (point8 k)).val → Good 47 a.val (point8 k).val := by
  unfold Good
  decide

theorem block8 (k : Fin 32) : FactsAt 47 mask pool (blockPoint 376 32 (by decide) 8 k) := by
  refine ⟨?_,scale8 k,domain8 k,parity8 k,undo8 k⟩
  intro i hi
  interval_cases i
  · exact v8_47 k
  · exact v8_94 k
  · exact v8_188 k
  · exact v8_376 k

end LonelyRunner.Seven.Production.P47
