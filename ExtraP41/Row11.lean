-- SPDX-License-Identifier: Apache-2.0
import ExtraP41.Data

namespace LonelyRunner.Seven.ExtraP41
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 82 := blockPoint 656 16 (by decide) 11 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 329,
    (mask 41 ((point k).val%41)).testBit a.val = true → Good 82 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 329,
    (mask 82 ((point k).val%82)).testBit a.val = true → Good 82 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 329,
    (mask 164 ((point k).val%164)).testBit a.val = true → Good 82 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 329,
    (mask 328 ((point k).val%328)).testBit a.val = true → Good 82 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 329,
    (mask 656 ((point k).val%656)).testBit a.val = true → Good 82 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬41 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 656 ∧ multiplier (point k).val%2 = 1 ∧ ¬41 ∣ multiplier (point k).val ∧
    (multiplier (point k).val*(point k).val%656 = 8 ∨ multiplier (point k).val*(point k).val%656 = 16) := by decide

private theorem dom : ∀ k : Fin 16, ¬41 ∣ (point k).val → (Extra.fold 41 (point k)).val%41 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, (Extra.fold 41 (point k)).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 329, Good 82 a.val (Extra.fold 41 (point k)).val →
    Good 82 a.val (point k).val := by unfold Good; decide

theorem block11 (k : Fin 16) : At (blockPoint 656 16 (by decide) 11 k) := by
  refine ⟨?_,scaling k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k

end LonelyRunner.Seven.ExtraP41
