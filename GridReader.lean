-- SPDX-License-Identifier: Apache-2.0
import CoverTree

namespace LonelyRunner.Seven.CoverTree

/-- Choose a sign by the prime residue and retain the full 8p residue. -/
def orient (p : ℕ) (r : Point p) : Point p :=
  if r.val % p ≤ p/2 then r else
    ⟨(8*p-r.val)%(8*p), Nat.mod_lt _ (by have := r.isLt; omega)⟩

/-- Finite arithmetic interface between cover trees and the original grid contract. -/
structure ReadOK (p : ℕ) (pool : List ℕ) : Prop where
  scale : ∀ r : Point p, ¬p ∣ r.val → 8 ∣ r.val → ∃ c : Point p,
    c.val%2 = 1 ∧ ¬p ∣ c.val ∧ c.val*r.val%(8*p) = 8
  domain : ∀ r : Point p, ¬p ∣ r.val → (orient p r).val%p ∈ pool
  parity : ∀ r : Point p, (orient p r).val%2 = r.val%2
  undo : ∀ r : Point p, ∀ a : Fin (4*p+1), Good p a.val (orient p r).val → Good p a.val r.val

theorem gridCloses_of_cover (prime : Nat.Prime p) (hp : 8 < 8*p)
    (row : Row) (ok : ∀ i ≤ 3, RowOK p row (2^i*p)) (pool : List ℕ) (reader : ReadOK p pool)
    (early : ℕ) (checked : cover p row (layers p row 3 p) 6 pool [] (anchor p row &&& early) = true) :
    GridCloses p := by
  intro w miss odds mult
  obtain ⟨j,hj⟩ := mult
  obtain ⟨c,odd,cp,scale⟩ := reader.scale (w j) (miss j) hj
  let s (i : Fin 7) : Point p := ⟨c.val*(w i).val%(8*p),Nat.mod_lt _ (by omega)⟩
  have noP i : ¬p ∣ (s i).val := by
    intro hd
    have h : p ∣ c.val * (w i).val := by
      simpa only [s,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (dvd_mul_left p 8)] using hd
    exact (prime.dvd_mul.mp h).elim cp (miss i)
  have parity i : (orient p (s i)).val%2 = (w i).val%2 := by
    rw [reader.parity]
    change (c.val*(w i).val%(8*p))%2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) p),Nat.mul_mod,odd,one_mul,
      Nat.mod_mod]
  let f (k : Fin 6) := orient p (s (j.succAbove k))
  let ys := List.ofFn f
  have domain (y) (hy : y ∈ ys) : y.val%p ∈ pool := by
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hy
    exact reader.domain _ (noP _)
  have ho : 2 ≤ (ys.filter (fun y => y.val%2 == 1)).length := by
    rw [← List.countP_eq_length_filter,List.countP_ofFn]
    obtain ⟨a,b,ne,ha,hb⟩ := odds
    have even : 2 ∣ (w j).val := dvd_trans (by decide : 2 ∣ 8) hj
    have aj : a ≠ j := fun eq => ha (eq ▸ even)
    have bj : b ≠ j := fun eq => hb (eq ▸ even)
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq aj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq bj
    apply Finset.one_lt_card.mpr
    refine ⟨k,?_,l,?_,fun he => ne (congrArg _ he)⟩
    all_goals simp only [Finset.mem_filter,Finset.mem_univ,true_and,beq_iff_eq,f,parity]
    all_goals simp only [Nat.dvd_iff_mod_eq_zero] at ha hb; omega
  obtain ⟨a,anchorGood,others⟩ := solve_of_checked hp row ok pool early checked ys
    (by simp [ys]) domain ho
  refine ⟨⟨a.val*c.val%(8*p),Nat.mod_lt _ (by omega)⟩,fun i => ?_⟩
  have g : Good p a.val (s i).val := by
    by_cases eq : i = j
    · simpa only [eq,s,scale] using anchorGood
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
      exact reader.undo _ a (others (f k) (List.mem_ofFn.mpr ⟨k,rfl⟩))
  simpa only [Good,s,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc] using g

end LonelyRunner.Seven.CoverTree
