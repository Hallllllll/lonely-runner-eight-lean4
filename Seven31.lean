-- SPDX-License-Identifier: Apache-2.0
import SevenCases
import Mathlib.Data.Fintype.Fin

namespace LonelyRunner.Seven

set_option maxRecDepth 16384
set_option maxHeartbeats 0

private theorem checked31 : sortedCheck 7 1 (gridCheck rows) = true := by
  change [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].all
    (fun x => sortedCheck 6 x (fun xs => gridCheck rows (x::xs))) = true
  simp only [List.all_cons,List.all_nil,prefix1,prefix2,prefix3,prefix4,prefix5,prefix6,prefix7,
    prefix8,prefix9,prefix10,prefix11,prefix12,prefix13,prefix14,prefix15,Bool.and_self]

/-- Choose the sign at modulus 31 and retain all three binary lift digits. -/
def orient (r : Fin 248) : Fin 248 :=
  if r.val % 31 ≤ 15 then r else ⟨(248-r.val)%248, Nat.mod_lt _ (by decide)⟩

private theorem orient_bounds : ∀ r : Fin 248, ¬31 ∣ r.val →
    1 ≤ (orient r).val % 31 ∧ (orient r).val % 31 < 16 := by decide

private theorem orient_shape : ∀ r : Fin 248, (orient r).val % 2 = r.val % 2 ∧
    (8 ∣ (orient r).val ↔ 8 ∣ r.val) := by decide

private theorem orient_good : ∀ r : Fin 248, ∀ a : Fin 125,
    Good 31 a.val (orient r).val → Good 31 a.val r.val := by
  unfold Good
  decide

theorem prime31 (v : Fin 7 → ℕ) (miss : ∀ i, ¬31 ∣ v i)
    (odds : ∃ j k, j ≠ k ∧ ¬2 ∣ v j ∧ ¬2 ∣ v k) (multiple : ∃ i, 8 ∣ v i) :
    ∃ a : Fin 248, ∀ i, Good 31 a.val (v i) := by
  classical
  let r (i : Fin 7) : Fin 248 := ⟨v i % 248, Nat.mod_lt _ (by decide)⟩
  let f (i : Fin 7) := orient (r i)
  let cmp (x y : Fin 248) := decide (x.val % 31 ≤ y.val % 31)
  let ys := (List.ofFn f).mergeSort cmp
  have perm : ys.Perm (List.ofFn f) := List.mergeSort_perm .. 
  have smod (i : Fin 7) (d : ℕ) (hd : d ∣ 248) : (r i).val % d = v i % d :=
    Nat.mod_mod_of_dvd _ hd
  have bound i : 1 ≤ (f i).val % 31 ∧ (f i).val % 31 < 16 := by
    apply orient_bounds
    simpa only [Nat.dvd_iff_mod_eq_zero,smod i 31 (by decide)] using miss i
  have odd i : (f i).val % 2 = v i % 2 := (orient_shape (r i)).1.trans (smod i 2 (by decide))
  have shape : Shape ys := by
    constructor
    · rw [(perm.filter _).length_eq, ← List.countP_eq_length_filter, List.countP_ofFn]
      obtain ⟨j,k,ne,hj,hk⟩ := odds
      apply (Finset.one_lt_card).mpr
      refine ⟨j,?_,k,?_,ne⟩
      all_goals simp only [Finset.mem_filter,Finset.mem_univ,true_and,beq_iff_eq,odd]
      all_goals simp only [Nat.dvd_iff_mod_eq_zero] at hj hk; omega
    · obtain ⟨i,hi⟩ := multiple
      refine ⟨f i,perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩),(orient_shape (r i)).2.mpr ?_⟩
      simpa only [Nat.dvd_iff_mod_eq_zero,smod i 8 (by decide)] using hi
  let xs := ys.map fun y => y.val % 31
  have sort : xs.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    have := List.pairwise_mergeSort (le := cmp) (by simp [cmp]; omega) (by simp [cmp]; omega) (List.ofFn f)
    simpa only [cmp,decide_eq_true_eq] using this
  have check := sortedCheck_sound (n:=7) (lo:=1) (f:=gridCheck rows) (xs:=xs) (by simp [xs,perm.length_eq]) sort (fun x hx => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (perm.mem_iff.mp hy)
    exact bound i) checked31
  obtain ⟨a,ha⟩ := gridCheck_sound rows rows31 rows62 rows124 rows248 ys shape check
  refine ⟨⟨a.val, by omega⟩, fun i => ?_⟩
  have hi := orient_good (r i) a (ha (f i) (perm.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  change Good 31 a.val (v i)
  change Good 31 a.val (v i % 248) at hi
  simpa only [Good,show 8*31 = 248 by decide,Nat.mul_mod_mod] using hi

/-- Removing the fully checked first prime leaves 26 finite grid obligations. -/
theorem remaining26 (fail : ¬ Holds 7) :
    ∃ v : Fin 7 → ℕ, (∀ i, 0 < v i) ∧ Staircase.Primitive v ∧ Function.Injective v ∧
      (∑ i, v i ≤ 28^6) ∧ (¬ ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i)) ∧
      (∃ j k, j ≠ k ∧ ¬2 ∣ v j ∧ ¬2 ∣ v k) ∧ (∃ i, 8 ∣ v i) ∧
      ∃ p ∈ primes.tail, (∀ i, ¬p ∣ v i) ∧ ∀ a : Fin (8*p), ∃ i, ¬Good p a.val (v i) := by
  obtain ⟨v,hv,prim,inj,hs,bad,odd,mult,p,hp,miss,nogrid⟩ := seven_obstruction fail
  refine ⟨v,hv,prim,inj,hs,bad,odd,mult,p,?_,miss,nogrid⟩
  have hp : p = 31 ∨ p ∈ primes.tail := List.mem_cons.mp hp
  rcases hp with rfl | hp
  · obtain ⟨a,ha⟩ := prime31 v miss odd mult
    obtain ⟨i,hi⟩ := nogrid a
    exact (hi (ha i)).elim
  · exact hp

/-- Finite contracts for the archive primes that remain after the 31 certificate. -/
def GridCloses (p : ℕ) : Prop :=
  ∀ w : Fin 7 → Fin (8*p), (∀ i, ¬p ∣ (w i).val) →
    (∃ j k, j ≠ k ∧ ¬2 ∣ (w j).val ∧ ¬2 ∣ (w k).val) → (∃ i, 8 ∣ (w i).val) →
    ∃ a : Fin (8*p), ∀ i, Good p a.val (w i).val

theorem holds_seven_of_remaining_grids (cert : ∀ p ∈ primes.tail, GridCloses p) : Holds 7 := by
  by_contra fail
  obtain ⟨v,_,_,_,_,_,⟨j,k,hjk,hj,hk⟩,⟨l,hl⟩,p,hp,miss,nogrid⟩ := remaining26 fail
  have pos : ∀ q ∈ primes.tail, 0 < q := by decide
  let w (i : Fin 7) : Fin (8*p) := ⟨v i % (8*p), Nat.mod_lt _ (Nat.mul_pos (by decide) (pos p hp))⟩
  have div (d : ℕ) (hd : d ∣ 8*p) (i : Fin 7) : d ∣ (w i).val ↔ d ∣ v i := by
    simp only [w,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hd]
  have even : 2 ∣ 8*p := dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _
  obtain ⟨a,ha⟩ := cert p hp w (fun i h => miss i ((div p (dvd_mul_left p 8) i).mp h))
    ⟨j,k,hjk,fun h => hj ((div 2 even j).mp h), fun h => hk ((div 2 even k).mp h)⟩
    ⟨l,(div 8 (dvd_mul_right 8 p) l).mpr hl⟩
  obtain ⟨i,hi⟩ := nogrid a
  exact hi (by simpa only [Good,w,Nat.mul_mod_mod] using ha i)

#print axioms holds_seven_of_remaining_grids
#print axioms prime31
#print axioms remaining26
end LonelyRunner.Seven
