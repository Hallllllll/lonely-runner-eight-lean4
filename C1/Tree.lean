-- SPDX-License-Identifier: Apache-2.0
import C1.Triple

namespace LonelyRunner.Seven.Fast
open CoverTree

/-- Stop at three remaining coordinates, certify the whole cube, and use the pair
checker and the original lift rules on states that still have uncovered triples. -/
def top (p w : Nat) (row : Row) (neg2 neg3 : Nat → Nat) (leaf : List Nat → Bool) :
    Nat → List Nat → List Nat → Nat → Bool
  | 0,ps,acc,u => sweep neg3 (4*p+1) u (tripleFull w) || test p w row neg2 leaf 3 ps acc u
  | n+1,ps,acc,u => fan (fun x next => top p w row neg2 neg3 leaf n next (x::acc) (u &&& row p x))
      (options (row p) u ps) ps

private theorem fan_mono {f g : Nat → List Nat → Bool} (opts pool : List Nat)
    (im : ∀ x∈opts, ∀ ps, (∀ y∈ps, y∈pool) → f x ps=true → g x ps=true)
    (h : fan f opts pool=true) : fan g opts pool=true := by
  induction opts generalizing pool with
  | nil => rfl
  | cons x xs ih =>
    simp only [fan,Bool.and_eq_true] at h ⊢
    exact ⟨im x (by simp) pool (fun _ hy => hy) h.1,ih _ (fun y hy ps sub =>
      im y (by simp [hy]) ps (fun z hz => List.mem_of_mem_erase (sub z hz))) h.2⟩

theorem top_sound {p w n row neg2 neg3 leaf pool acc u}
    (two : NegOK w (row p) neg2) (three : ThreeOK w (row p) neg3)
    (dom : Domain w pool) (h : top p w row neg2 neg3 leaf n pool acc u=true) :
    cover p row leaf (n+3) pool acc u=true := by
  induction n generalizing pool acc u with
  | zero =>
    simp only [top,Bool.or_eq_true] at h
    exact h.elim (fun eq => triple_closed three dom eq leaf) (test_sound two dom)
  | succ n ih =>
    exact fan_mono _ _ (fun _ _ _ sub child => ih (fun x hx => dom x (sub x hx)) child) h

end LonelyRunner.Seven.Fast
