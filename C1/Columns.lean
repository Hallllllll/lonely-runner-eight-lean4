-- SPDX-License-Identifier: Apache-2.0
import C1.Pair

namespace LonelyRunner.Seven.Fast

def negAt (w m : Nat) (raw : Nat → Nat) (a : Nat) :=
  if a % 8 = 0 ∧ a / 8 < m then raw (a/8) else full w

theorem negAt_ok {w m : Nat} {r col raw : Nat → Nat}
    (bits : ∀ k : Fin m, ∀ i : Fin w, (col k.val).testBit i.val=(r (i.val+1)).testBit (8*k.val))
    (pairs : ∀ k : Fin m, raw k.val = full w ^^^ tile w (col k.val) w (col k.val)) :
    NegOK w r (negAt w m raw) := by
  intro a i j hi hj h
  have bound : i+w*j<w*w := by
    have t:=Nat.mul_le_mul_left w (show j+1≤w by omega)
    rw [Nat.mul_succ] at t; omega
  have top : (full w).testBit (i+w*j)=true := by simpa [full,Nat.testBit_two_pow_sub_one] using bound
  unfold negAt at h
  split at h
  next ha =>
    let k : Fin m := ⟨a/8,ha.2⟩
    rw [pairs k,Nat.testBit_xor,top,tile_bit _ _ hi hj] at h
    have both : (col k.val).testBit j=true ∧ (col k.val).testBit i=true := by
      simpa [Bool.and_eq_true] using h
    have eq : 8*k.val=a := by dsimp [k]; omega
    rw [bits k ⟨j,hj⟩,bits k ⟨i,hi⟩,eq] at both
    exact ⟨both.2,both.1⟩
  next => simp [top] at h

theorem dom_of_all {w : Nat} {pool : List Nat}
    (h : pool.all (fun x => decide (0<x ∧ x≤w))=true) : Domain w pool := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp h x hx)

end LonelyRunner.Seven.Fast
