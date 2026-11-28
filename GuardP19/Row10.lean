-- SPDX-License-Identifier: Apache-2.0
import GuardP19.Data

namespace LonelyRunner.Seven.GuardP19
open CoverTree Guarded
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private def point (k : Fin 16) : Point 38 := blockPoint 304 16 (by decide) 10 k

private theorem valid0 : ∀ k : Fin 16, ∀ a : Fin 153,
    (mask 19 ((point k).val%19)).testBit a.val = true → Good 38 a.val (point k).val := by
  unfold Good
  decide

private theorem valid1 : ∀ k : Fin 16, ∀ a : Fin 153,
    (mask 38 ((point k).val%38)).testBit a.val = true → Good 38 a.val (point k).val := by
  unfold Good
  decide

private theorem valid2 : ∀ k : Fin 16, ∀ a : Fin 153,
    (mask 76 ((point k).val%76)).testBit a.val = true → Good 38 a.val (point k).val := by
  unfold Good
  decide

private theorem valid3 : ∀ k : Fin 16, ∀ a : Fin 153,
    (mask 152 ((point k).val%152)).testBit a.val = true → Good 38 a.val (point k).val := by
  unfold Good
  decide

private theorem valid4 : ∀ k : Fin 16, ∀ a : Fin 153,
    (mask 304 ((point k).val%304)).testBit a.val = true → Good 38 a.val (point k).val := by
  unfold Good
  decide

private theorem scaling : ∀ k : Fin 16, ¬19 ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < 304 ∧ multiplier (point k).val%2 = 1 ∧ ¬19 ∣ multiplier (point k).val ∧
    multiplier (point k).val*(point k).val%304 ∈ ([8, 16] : List ℕ) := by decide

private theorem cls : ∀ k : Fin 16, vclass (Guarded.fold 19 (m := 38) (point k)).val = vclass (point k).val := by decide
private theorem dom : ∀ k : Fin 16, ¬19 ∣ (point k).val → ((Guarded.fold 19 (m := 38) (point k))).val%19 ∈ pool := by decide
private theorem par : ∀ k : Fin 16, ((Guarded.fold 19 (m := 38) (point k))).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin 153, Good 38 a.val ((Guarded.fold 19 (m := 38) (point k))).val →
    Good 38 a.val (point k).val := by unfold Good; decide

theorem block10 (k : Fin 16) : At (blockPoint 304 16 (by decide) 10 k) := by
  refine ⟨?_,scaling k,cls k,dom k,par k,undo k⟩
  intro i
  fin_cases i
  · exact valid0 k
  · exact valid1 k
  · exact valid2 k
  · exact valid3 k
  · exact valid4 k

end LonelyRunner.Seven.GuardP19
