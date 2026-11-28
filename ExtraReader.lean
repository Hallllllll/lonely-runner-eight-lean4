-- SPDX-License-Identifier: Apache-2.0
import ExtraTree

namespace LonelyRunner.Seven.Extra
open CoverTree

/-- The doubled grid keeps both even lifts of the normalized multiple of eight. -/
def DoubleGrid (p : ℕ) : Prop :=
  ∀ w : Fin 7 → Point (2*p), (∀ i, ¬p ∣ (w i).val) →
    (∃ j k, j ≠ k ∧ ¬2 ∣ (w j).val ∧ ¬2 ∣ (w k).val) → (∃ i, 8 ∣ (w i).val) →
    ∃ a : Point (2*p), ∀ i, Good (2*p) a.val (w i).val

def fold (p : ℕ) (r : Point (2*p)) : Point (2*p) :=
  if r.val % p ≤ p / 2 then r else
    ⟨(8*(2*p) - r.val) % (8*(2*p)), Nat.mod_lt _ (by have := r.isLt; omega)⟩

structure DoubleReader (p : ℕ) (pool : List ℕ) : Prop where
  scale : ∀ r : Point (2*p), ¬p ∣ r.val → 8 ∣ r.val →
    ∃ c : Point (2*p), c.val%2 = 1 ∧ ¬p ∣ c.val ∧
      ∃ A : ℕ, (A = 8 ∨ A = 16) ∧ c.val*r.val%(8*(2*p)) = A
  domain : ∀ r : Point (2*p), ¬p ∣ r.val → (fold p r).val%p ∈ pool
  parity : ∀ r : Point (2*p), (fold p r).val%2 = r.val%2
  undo : ∀ r : Point (2*p), ∀ a : Fin (4*(2*p)+1),
    Good (2*p) a.val (fold p r).val → Good (2*p) a.val r.val

theorem doubleGrid_of_anchors (prime : p.Prime) (pool : List ℕ) (reader : DoubleReader p pool)
    (solve : ∀ A : ℕ, A = 8 ∨ A = 16 → ∀ ys : List (Point (2*p)), ys.length = 6 →
      (∀ y ∈ ys, y.val%p ∈ pool) → 2 ≤ (ys.filter (fun y => y.val%2 == 1)).length →
      Extra.Solves (2*p) A ys) : DoubleGrid p := by
  have hp := prime.pos
  intro w miss odds mult
  obtain ⟨j,hj⟩ := mult
  obtain ⟨c,odd,cp,A,hA,scale⟩ := reader.scale (w j) (miss j) hj
  let s (i : Fin 7) : Point (2*p) := ⟨c.val*(w i).val%(8*(2*p)),Nat.mod_lt _ (by omega)⟩
  have noP i : ¬p ∣ (s i).val := by
    intro hd
    have h : p ∣ c.val * (w i).val := by
      simpa only [s,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right (dvd_mul_left p 2) 8)] using hd
    exact (prime.dvd_mul.mp h).elim cp (miss i)
  have parity i : (fold p (s i)).val%2 = (w i).val%2 := by
    rw [reader.parity]
    change (c.val*(w i).val%(8*(2*p)))%2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) (2*p)),Nat.mul_mod,odd,one_mul,
      Nat.mod_mod]
  let f (k : Fin 6) := fold p (s (j.succAbove k))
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
  obtain ⟨a,anchorGood,others⟩ := solve A hA ys (by simp [ys]) domain ho
  refine ⟨⟨a.val*c.val%(8*(2*p)),Nat.mod_lt _ (by omega)⟩,fun i => ?_⟩
  have g : Good (2*p) a.val (s i).val := by
    by_cases eq : i = j
    · simpa only [eq,s,scale] using anchorGood
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
      exact reader.undo _ a (others (f k) (List.mem_ofFn.mpr ⟨k,rfl⟩))
  simpa only [Good,s,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc] using g

#print axioms doubleGrid_of_anchors
end LonelyRunner.Seven.Extra
