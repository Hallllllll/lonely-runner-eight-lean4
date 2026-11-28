-- SPDX-License-Identifier: Apache-2.0
import ExtraP23.Data

namespace LonelyRunner.Seven.ExtraP23
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 46 := blockPoint 368 16 (by decide) 21 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 185,
    (mask 23 ((point k).val%23)).testBit a.val = true → Good 46 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 185,
    (mask 46 ((point k).val%46)).testBit a.val = true → Good 46 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 185,
    (mask 92 ((point k).val%92)).testBit a.val = true → Good 46 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 185,
    (mask 184 ((point k).val%184)).testBit a.val = true → Good 46 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 185,
    (mask 368 ((point k).val%368)).testBit a.val = true → Good 46 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬23 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 368 ∧ multiplier (point k).val%2 = 1 ∧ ¬23 ∣ multiplier (point k).val ∧
    (multiplier (point k).val*(point k).val%368 = 8 ∨ multiplier (point k).val*(point k).val%368 = 16) := by decide

private theorem dom : ∀ k : Fin 16, ¬23 ∣ (point k).val → (Extra.fold 23 (point k)).val%23 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, (Extra.fold 23 (point k)).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 185, Good 46 a.val (Extra.fold 23 (point k)).val →
    Good 46 a.val (point k).val := by unfold Good; decide

theorem block21 (k : Fin 16) : At (blockPoint 368 16 (by decide) 21 k) := by
  refine ⟨?_,scaling k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k

end LonelyRunner.Seven.ExtraP23
