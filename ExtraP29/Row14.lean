-- SPDX-License-Identifier: Apache-2.0
import ExtraP29.Data

namespace LonelyRunner.Seven.ExtraP29
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 58 := blockPoint 464 16 (by decide) 14 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 233,
    (mask 29 ((point k).val%29)).testBit a.val = true → Good 58 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 233,
    (mask 58 ((point k).val%58)).testBit a.val = true → Good 58 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 233,
    (mask 116 ((point k).val%116)).testBit a.val = true → Good 58 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 233,
    (mask 232 ((point k).val%232)).testBit a.val = true → Good 58 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 233,
    (mask 464 ((point k).val%464)).testBit a.val = true → Good 58 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬29 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 464 ∧ multiplier (point k).val%2 = 1 ∧ ¬29 ∣ multiplier (point k).val ∧
    (multiplier (point k).val*(point k).val%464 = 8 ∨ multiplier (point k).val*(point k).val%464 = 16) := by decide

private theorem dom : ∀ k : Fin 16, ¬29 ∣ (point k).val → (Extra.fold 29 (point k)).val%29 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, (Extra.fold 29 (point k)).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 233, Good 58 a.val (Extra.fold 29 (point k)).val →
    Good 58 a.val (point k).val := by unfold Good; decide

theorem block14 (k : Fin 16) : At (blockPoint 464 16 (by decide) 14 k) := by
  refine ⟨?_,scaling k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k

end LonelyRunner.Seven.ExtraP29
