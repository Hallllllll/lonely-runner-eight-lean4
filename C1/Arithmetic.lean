-- SPDX-License-Identifier: Apache-2.0
import GridReader

namespace LonelyRunner.Seven.Fast
open CoverTree

def word (p x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => word p x n ||| (if p≤n*x%(8*p) ∧ n*x%(8*p)≤7*p then 2^n else 0)

theorem word_good {p x n a : Nat} (h : (word p x n).testBit a=true) : Good p a x := by
  induction n with
  | zero => simp [word] at h
  | succ n ih =>
    simp only [word,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with lo | hi
    · exact ih lo
    · split at hi
      next g => simp [Nat.testBit_two_pow] at hi; exact hi ▸ g
      next => simp at hi

theorem finalRows {p : Nat} (row : Row)
    (eq : ∀ r : Point p, row (8*p) r.val=word p r.val (4*p+1)) : CoverTree.RowOK p row (8*p) := by
  intro r a h
  rw [Nat.mod_eq_of_lt r.isLt,eq r] at h
  exact word_good h

theorem halfRows {p d : Nat} (hd : 0<d) (row : Row)
    (eq : ∀ x : Fin d, row d x.val = row (2*d) x.val &&& row (2*d) (x.val+d))
    (hi : CoverTree.RowOK p row (2*d)) : CoverTree.RowOK p row d := by
  intro r a h
  let x : Fin d := ⟨r.val%d,Nat.mod_lt _ hd⟩
  rw [eq x,Nat.testBit_and,Bool.and_eq_true] at h
  apply hi
  have hm := Nat.mod_mod_of_dvd r.val (dvd_mul_left d 2)
  have lt := Nat.mod_lt r.val (show 0<2*d by omega)
  by_cases small : r.val%(2*d)<d
  · rw [Nat.mod_eq_of_lt small] at hm
    simpa [hm,x] using h.1
  · rw [Nat.mod_eq_sub_mod (show d ≤ r.val%(2*d) by omega),Nat.mod_eq_of_lt (by omega)] at hm
    have eq' : r.val%(2*d)=x.val+d := by dsimp [x]; omega
    simpa only [eq'] using h.2

theorem undoGood {p : Nat} (r : Point p) (a : Fin (4*p+1))
    (h : Good p a.val (CoverTree.orient p r).val) : Good p a.val r.val := by
  unfold CoverTree.orient at h
  split at h
  · exact h
  · change Good p a.val ((8*p-r.val)%(8*p)) at h
    unfold Good at h ⊢
    rw [Nat.mul_mod_mod] at h
    have le := r.isLt
    let D := 8*p
    let b := a.val*(D-r.val)%D
    let c := a.val*r.val%D
    have bnd : b<D := Nat.mod_lt _ (by dsimp [D]; omega)
    have cnd : c<D := Nat.mod_lt _ (by dsimp [D]; omega)
    have zero : (b+c)%D=0 := by
      dsimp [b,c]
      rw [←Nat.add_mod,←Nat.mul_add,Nat.sub_add_cancel (by dsimp [D]; omega),Nat.mul_mod_left]
    have pos : 0<b := by dsimp [b,D]; omega
    by_cases s : b+c<D
    · rw [Nat.mod_eq_of_lt s] at zero; omega
    · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at zero
      change p≤c ∧ c≤7*p
      change p≤b ∧ b≤7*p at h
      dsimp [D] at zero
      omega

end LonelyRunner.Seven.Fast
