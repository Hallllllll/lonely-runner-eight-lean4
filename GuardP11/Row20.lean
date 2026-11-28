-- SPDX-License-Identifier: Apache-2.0
import GuardP11.Data

namespace LonelyRunner.Seven.GuardP11
open CoverTree Guarded
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 44 := blockPoint 352 16 (by decide) 20 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 11 ((point k).val%11)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 22 ((point k).val%22)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 44 ((point k).val%44)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 88 ((point k).val%88)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 176 ((point k).val%176)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem valid5 : ∀ k : Fin 16, ∀ a : Fin 177,
    (mask 352 ((point k).val%352)).testBit a.val = true → Good 44 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬11 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 352 ∧ multiplier (point k).val%2 = 1 ∧ ¬11 ∣ multiplier (point k).val ∧
    multiplier (point k).val*(point k).val%352 ∈ ([8, 16, 32] : List ℕ) := by decide

private theorem cls : ∀ k : Fin 16, vclass (Guarded.fold 11 (m := 44) (point k)).val = vclass (point k).val := by decide
private theorem dom : ∀ k : Fin 16, ¬11 ∣ (point k).val → ((Guarded.fold 11 (m := 44) (point k))).val%11 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, ((Guarded.fold 11 (m := 44) (point k))).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 177, Good 44 a.val ((Guarded.fold 11 (m := 44) (point k))).val →
    Good 44 a.val (point k).val := by unfold Good; decide

theorem block20 (k : Fin 16) : At (blockPoint 352 16 (by decide) 20 k) := by
  refine ⟨?_,scaling k,cls k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k
  · exact valid5 k

end LonelyRunner.Seven.GuardP11
