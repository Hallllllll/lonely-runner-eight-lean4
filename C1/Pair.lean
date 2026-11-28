-- SPDX-License-Identifier: Apache-2.0
import GridReader

namespace LonelyRunner.Seven.Fast
open CoverTree

/-- Replicate a row of bits into the lanes selected by a second mask. -/
def tile (w pat : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, b => (if b.testBit 0 then pat % 2^w else 0) ||| ((tile w pat n (b/2)) <<< w)

theorem tile_bit {w i j n : Nat} (pat b : Nat) (hi : i<w) (hj : j<n) :
    (tile w pat n b).testBit (i+w*j) = (b.testBit j && pat.testBit i) := by
  induction n generalizing j b with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [tile,Nat.mul_zero,Nat.add_zero,Nat.testBit_or,Nat.testBit_shiftLeft,
        show ¬i≥w by omega,decide_false,Bool.false_and,Bool.or_false]
      split <;> simp_all [Nat.testBit_mod_two_pow]
    | succ j =>
      have eq : i+w*(j+1)=i+w*j+w := by rw [Nat.mul_succ]; omega
      have far : w ≤ i+w*j+w := by omega
      have small : (if b.testBit 0 then pat%2^w else 0) < 2^w := by
        split <;> simp [Nat.mod_lt _ (Nat.two_pow_pos _),Nat.two_pow_pos]
      have zero := Nat.testBit_lt_two_pow (lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide : 0<2) far))
      simp only [tile,eq,Nat.testBit_or,zero,Bool.false_or,Nat.testBit_shiftLeft,far,
        decide_true,Bool.true_and,Nat.add_sub_cancel]
      rw [ih _ (by omega),Nat.testBit_div_two]

/-- Remove all pairs witnessed by each set bit of the common numerator mask. -/
def sweep (neg : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0,_,left => left == 0
  | n+1,u,left =>
    left == 0 || (u != 0 && sweep neg n (u % 2^u.log2) (left &&& neg u.log2))

theorem sweep_hit {neg : Nat → Nat} {n u left k : Nat} (hit : left.testBit k=true)
    (h : sweep neg n u left=true) : ∃ a, u.testBit a=true ∧ (neg a).testBit k=false := by
  induction n generalizing u left with
  | zero => simp [sweep] at h; simp [h] at hit
  | succ n ih =>
    have ne : left ≠ 0 := by intro e; simp [e] at hit
    simp only [sweep,beq_iff_eq.mpr, Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at h
    obtain ⟨nu,sub⟩ := h.resolve_left ne
    by_cases keep : (neg u.log2).testBit k=true
    · obtain ⟨a,ha,ok⟩ := ih (by simpa [Nat.testBit_and,hit,keep] : (left &&& neg u.log2).testBit k=true) sub
      simp [Nat.testBit_mod_two_pow] at ha
      exact ⟨a,ha.2,ok⟩
    · exact ⟨u.log2,Nat.testBit_log2 nu,by simpa using keep⟩

def Domain (w : Nat) (pool : List Nat) := ∀ x∈pool, 0<x ∧ x≤w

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

def NegOK (w : Nat) (r neg : Nat → Nat) := ∀ (a i j : Nat), i<w → j<w →
    (neg a).testBit (i+w*j)=false → (r (i+1)).testBit a=true ∧ (r (j+1)).testBit a=true

def full (w : Nat) := 2^(w*w)-1

theorem pair_closed {p w : Nat} {row : Row} {neg : Nat → Nat} (ok : NegOK w (row p) neg)
    {pool acc : List Nat} (dom : Domain w pool) {n u : Nat}
    (h : sweep neg n u (full w)=true) (leaf : List Nat → Bool) :
    cover p row leaf 2 pool acc u=true := by
  simp only [cover]
  apply fan_all
  intro x hx ps hps
  apply fan_all
  intro y hy _ _
  obtain ⟨xp,xw⟩ := dom x (option_mem hx)
  obtain ⟨yp,yw⟩ := dom y (hps y (option_mem hy))
  have ix : x-1<w := by omega
  have iy : y-1<w := by omega
  have klt : x-1+w*(y-1)<w*w := by
    have step:=Nat.mul_le_mul_left w (show y-1+1≤w by omega)
    rw [Nat.mul_succ] at step
    omega
  obtain ⟨a,hu,hneg⟩ := sweep_hit (by simpa [full,Nat.testBit_two_pow_sub_one] using klt) h
  obtain ⟨bx,by'⟩ := ok a _ _ ix iy hneg
  rw [Nat.sub_add_cancel (by omega : 1≤x)] at bx
  rw [Nat.sub_add_cancel (by omega : 1≤y)] at by'
  have bit : ((u &&& row p x) &&& row p y).testBit a=true := by simp [Nat.testBit_and,hu,bx,by']
  have nz : (u &&& row p x) &&& row p y ≠ 0 := by intro e; simp [e] at bit
  simp [nz]

def test (p w : Nat) (row : Row) (neg : Nat → Nat) (leaf : List Nat → Bool) : Nat → List Nat → List Nat → Nat → Bool
  | 0,_,acc,u => u != 0 || leaf acc
  | n+1,pool,acc,u =>
    (n==1 && sweep neg (4*p+1) u (full w)) ||
    fan (fun x ps => test p w row neg leaf n ps (x::acc) (u &&& row p x)) (options (row p) u pool) pool

private theorem fan_mono {f g : Nat → List Nat → Bool} (opts pool : List Nat)
    (im : ∀ x∈opts, ∀ ps, (∀ y∈ps, y∈pool) → f x ps=true → g x ps=true)
    (h : fan f opts pool=true) : fan g opts pool=true := by
  induction opts generalizing pool with
  | nil => rfl
  | cons x xs ih =>
    simp only [fan,Bool.and_eq_true] at h ⊢
    exact ⟨im x (by simp) pool (fun _ hy => hy) h.1,ih _ (fun y hy ps sub =>
      im y (by simp [hy]) ps (fun z hz => List.mem_of_mem_erase (sub z hz))) h.2⟩

theorem test_sound {p w n row neg leaf pool acc u} (ok : NegOK w (row p) neg)
    (dom : Domain w pool) (h : test p w row neg leaf n pool acc u=true) :
    cover p row leaf n pool acc u=true := by
  induction n generalizing pool acc u with
  | zero => exact h
  | succ n ih =>
    simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨rfl,cert⟩ | next
    · exact pair_closed ok dom cert _
    · exact fan_mono _ _ (fun _ _ _ sub child => ih (fun x hx => dom x (sub x hx)) child) next

end LonelyRunner.Seven.Fast
