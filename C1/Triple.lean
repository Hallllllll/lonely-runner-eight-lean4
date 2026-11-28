-- SPDX-License-Identifier: Apache-2.0
import C1.Columns

namespace LonelyRunner.Seven.Fast
open CoverTree

def triLen : Nat → Nat | 0 => 0 | n+1 => triLen n + (n+1)
def cubeLen : Nat → Nat | 0 => 0 | n+1 => cubeLen n + triLen (n+1)
def catBits (n hi lo : Nat) := 2^n*hi + lo % 2^n

private theorem lowBit (n hi lo i : Nat) (lt : i<n) :
    (catBits n hi lo).testBit i=lo.testBit i := by
  simp [catBits,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)),lt,Nat.testBit_mod_two_pow]
private theorem highBit (n hi lo i : Nat) :
    (catBits n hi lo).testBit (n+i)=hi.testBit i := by
  simp [catBits,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]

def triangle (c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => catBits (triLen n) (if c.testBit n then c else 0) (triangle c n)

def cube (c : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => catBits (cubeLen n) (if c.testBit n then triangle c (n+1) else 0) (cube c n)

private theorem triBound {i j w : Nat} (ij : i≤j) (jw : j<w) : triLen j+i<triLen w := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [triLen]
    rcases Nat.eq_or_lt_of_le (show j≤n by omega) with rfl|lt
    · omega
    · have := ih lt; omega

private theorem cubeBound {i j k w : Nat} (ij : i≤j) (jk : j≤k) (kw : k<w) :
    cubeLen k+(triLen j+i)<cubeLen w := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [cubeLen]
    rcases Nat.eq_or_lt_of_le (show k≤n by omega) with rfl|lt
    · have := triBound ij (show j<k+1 by omega); omega
    · have := ih lt; omega

private theorem triangle_bit {c i j w : Nat} (ij : i≤j) (jw : j<w) :
    (triangle c w).testBit (triLen j+i) = (c.testBit i && c.testBit j) := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [triangle]
    rcases Nat.eq_or_lt_of_le (show j≤n by omega) with rfl|lt
    · rw [highBit]; split <;> simp_all
    · rw [lowBit _ _ _ _ (triBound ij lt),ih lt]

theorem cube_bit {c i j k w : Nat} (ij : i≤j) (jk : j≤k) (kw : k<w) :
    (cube c w).testBit (cubeLen k+(triLen j+i)) =
      (c.testBit i && c.testBit j && c.testBit k) := by
  induction w with
  | zero => omega
  | succ n ih =>
    simp only [cube]
    rcases Nat.eq_or_lt_of_le (show k≤n by omega) with rfl|lt
    · rw [highBit]
      split
      next hk => simp [hk,triangle_bit ij (show j<k+1 by omega)]
      next hk => simp_all
    · rw [lowBit _ _ _ _ (cubeBound ij jk lt),ih lt]

def tripleFull (w : Nat) := 2^cubeLen w-1
def negThree (w m : Nat) (raw : Nat → Nat) (a : Nat) :=
  if a % 8 = 0 ∧ a / 8 < m then raw (a/8) else tripleFull w

def ThreeOK (w : Nat) (r neg : Nat → Nat) := ∀ a i j k : Nat, i≤j → j≤k → k<w →
    (neg a).testBit (cubeLen k+(triLen j+i))=false →
    (r (i+1)).testBit a=true ∧ (r (j+1)).testBit a=true ∧ (r (k+1)).testBit a=true

theorem negThree_ok {w m : Nat} {r col raw : Nat → Nat}
    (bits : ∀ k : Fin m, ∀ i : Fin w, (col k.val).testBit i.val=(r (i.val+1)).testBit (8*k.val))
    (cert : ∀ k : Fin m, raw k.val = tripleFull w ^^^ cube (col k.val) w) :
    ThreeOK w r (negThree w m raw) := by
  intro a i j k ij jk kw h
  have top : (tripleFull w).testBit (cubeLen k+(triLen j+i))=true := by
    simpa [tripleFull,Nat.testBit_two_pow_sub_one] using cubeBound ij jk kw
  unfold negThree at h
  split at h
  next ha =>
    let t : Fin m := ⟨a/8,ha.2⟩
    rw [cert t,Nat.testBit_xor,top,cube_bit ij jk kw] at h
    have b : ((col t.val).testBit i=true ∧ (col t.val).testBit j=true) ∧ (col t.val).testBit k=true := by
      simpa [Bool.and_eq_true] using h
    have eq : 8*t.val=a := by dsimp [t]; omega
    rw [bits t ⟨i,by omega⟩,bits t ⟨j,by omega⟩,bits t ⟨k,kw⟩,eq] at b
    exact ⟨b.1.1,b.1.2,b.2⟩
  next => simp [top] at h

private theorem fan_all {f : Nat → List Nat → Bool} {opts pool : List Nat}
    (sub : ∀ x ∈ opts, ∀ ps : List Nat, (∀ y∈ps, y∈pool) → f x ps=true) :
    fan f opts pool=true := by
  induction opts generalizing pool with
  | nil => rfl
  | cons x xs ih =>
    simp only [fan,Bool.and_eq_true]
    exact ⟨sub x (by simp) pool (fun _ h => h),ih (fun y hy q hq => sub y (by simp [hy]) q
      (fun z hz => List.mem_of_mem_erase (hq z hz)))⟩

private theorem option_mem {r u pool x} (h : x ∈ options r u pool) : x∈pool := by
  unfold options at h
  split at h
  · exact (List.mem_filter.mp h).1
  · exact h

theorem triple_closed {p w : Nat} {row : Row} {neg : Nat → Nat} (ok : ThreeOK w (row p) neg)
    {pool acc : List Nat} (dom : Domain w pool) {n u : Nat}
    (h : sweep neg n u (tripleFull w)=true) (leaf : List Nat → Bool) :
    cover p row leaf 3 pool acc u=true := by
  have sorted (x y z : Nat) (hx : 0<x) (xy : x≤y) (yz : y≤z) (zw : z≤w) :
      ∃ a, u.testBit a=true ∧ (row p x).testBit a=true ∧ (row p y).testBit a=true ∧ (row p z).testBit a=true := by
    have ij : x-1≤y-1 := by omega
    have jk : y-1≤z-1 := by omega
    have kw : z-1<w := by omega
    have b := cubeBound ij jk kw
    obtain ⟨a,ha,hn⟩ := sweep_hit (by simpa [tripleFull,Nat.testBit_two_pow_sub_one] using b) h
    obtain ⟨b₁,b₂,b₃⟩ := ok a _ _ _ ij jk kw hn
    exact ⟨a,ha,by simpa [Nat.sub_add_cancel (by omega : 1≤x)] using b₁,
      by simpa [Nat.sub_add_cancel (by omega : 1≤y)] using b₂,
      by simpa [Nat.sub_add_cancel (by omega : 1≤z)] using b₃⟩
  simp only [cover]
  apply fan_all; intro x hx xs subx
  apply fan_all; intro y hy ys suby
  apply fan_all; intro z hz _ _
  obtain ⟨xp,xw⟩ := dom _ (option_mem hx)
  obtain ⟨yp,yw⟩ := dom _ (subx _ (option_mem hy))
  obtain ⟨zp,zw⟩ := dom _ (subx _ (suby _ (option_mem hz)))
  have haveBit : ∃ a, u.testBit a=true ∧ (row p x).testBit a=true ∧ (row p y).testBit a=true ∧
      (row p z).testBit a=true := by
    rcases le_total x y with xy|yx
    · rcases le_total y z with yz|zy
      · exact sorted x y z xp xy yz zw
      · rcases le_total x z with xz|zx
        · simpa only [and_comm,and_left_comm,and_assoc] using sorted x z y xp xz zy yw
        · simpa only [and_comm,and_left_comm,and_assoc] using sorted z x y zp zx xy yw
    · rcases le_total x z with xz|zx
      · simpa only [and_comm,and_left_comm,and_assoc] using sorted y x z yp yx xz zw
      · rcases le_total y z with yz|zy
        · simpa only [and_comm,and_left_comm,and_assoc] using sorted y z x yp yz zx xw
        · simpa only [and_comm,and_left_comm,and_assoc] using sorted z y x zp zy yx xw
  obtain ⟨a,ha,bx,by',bz⟩ := haveBit
  have bit : (((u &&& row p x) &&& row p y) &&& row p z).testBit a=true := by
    simp [Nat.testBit_and,ha,bx,by',bz]
  have nz : (((u &&& row p x) &&& row p y) &&& row p z) ≠ 0 := by intro e; simp [e] at bit
  simp [nz]

end LonelyRunner.Seven.Fast
