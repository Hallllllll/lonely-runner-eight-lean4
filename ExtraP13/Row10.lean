-- SPDX-License-Identifier: Apache-2.0
import ExtraP13.Data

namespace LonelyRunner.Seven.ExtraP13
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 26 := blockPoint 208 16 (by decide) 10 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 105,
    (mask 13 ((point k).val%13)).testBit a.val = true → Good 26 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 105,
    (mask 26 ((point k).val%26)).testBit a.val = true → Good 26 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 105,
    (mask 52 ((point k).val%52)).testBit a.val = true → Good 26 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 105,
    (mask 104 ((point k).val%104)).testBit a.val = true → Good 26 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 105,
    (mask 208 ((point k).val%208)).testBit a.val = true → Good 26 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬13 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 208 ∧ multiplier (point k).val%2 = 1 ∧ ¬13 ∣ multiplier (point k).val ∧
    (multiplier (point k).val*(point k).val%208 = 8 ∨ multiplier (point k).val*(point k).val%208 = 16) := by decide

private theorem dom : ∀ k : Fin 16, ¬13 ∣ (point k).val → (Extra.fold 13 (point k)).val%13 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, (Extra.fold 13 (point k)).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 105, Good 26 a.val (Extra.fold 13 (point k)).val →
    Good 26 a.val (point k).val := by unfold Good; decide

theorem block10 (k : Fin 16) : At (blockPoint 208 16 (by decide) 10 k) := by
  refine ⟨?_,scaling k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k

end LonelyRunner.Seven.ExtraP13
