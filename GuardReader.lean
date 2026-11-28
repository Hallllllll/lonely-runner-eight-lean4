-- SPDX-License-Identifier: Apache-2.0
import GuardTree

namespace LonelyRunner.Seven.Guarded
open CoverTree

/-- The doubled grid keeps both even lifts of the normalized multiple of eight. -/
def Grid (p m : ℕ) : Prop :=
  ∀ w : Fin 7 → Point m, (∀ i, ¬p ∣ (w i).val) →
    (∃ j k, j ≠ k ∧ ¬2 ∣ (w j).val ∧ ¬2 ∣ (w k).val) → (∃ i, 8 ∣ (w i).val) →
    (∀ j : Fin 7, 8 ∣ (w j).val → limited (List.ofFn fun k : Fin 6 => (w (j.succAbove k)).val) = false) →
    ∃ a : Point m, ∀ i, Good m a.val (w i).val

def fold (p : ℕ) {m : ℕ} (r : Point m) : Point m :=
  if r.val % p ≤ p / 2 then r else
    ⟨(8*m - r.val) % (8*m), Nat.mod_lt _ (by have := r.isLt; omega)⟩

structure Reader (p m : ℕ) (anchors pool : List ℕ) : Prop where
  scale : ∀ r : Point m, ¬p ∣ r.val → 8 ∣ r.val →
    ∃ c : Point m, c.val%2 = 1 ∧ ¬p ∣ c.val ∧
      ∃ A : ℕ, A ∈ anchors ∧ c.val*r.val%(8*m) = A
  cls : ∀ r : Point m, vclass (Guarded.fold p r).val = vclass r.val
  domain : ∀ r : Point m, ¬p ∣ r.val → (Guarded.fold p r).val%p ∈ pool
  parity : ∀ r : Point m, (Guarded.fold p r).val%2 = r.val%2
  undo : ∀ r : Point m, ∀ a : Fin (4*m+1),
    Good m a.val (Guarded.fold p r).val → Good m a.val r.val

private theorem class_mul {c r m : ℕ} (odd : c%2 = 1) :
    vclass ((c*r)%(8*m)) = vclass r := by
  have table : ∀ x y : Fin 8, x.val%2 = 1 → vclass (x.val*y.val) = vclass y.val := by decide
  have h := table ⟨c%8,Nat.mod_lt _ (by decide)⟩ ⟨r%8,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using odd)
  simpa only [vclass,Nat.mod_mod_of_dvd _ (dvd_mul_right 8 m),Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mod_mod] using h

theorem grid_of_anchors (prime : p.Prime) (pm : p ∣ m) (hm : 0 < m) (anchors pool : List ℕ)
    (reader : Reader p m anchors pool)
    (solve : ∀ A ∈ anchors, ∀ ys : List (Point m), ys.length = 6 →
      (∀ y ∈ ys, y.val%p ∈ pool) → limited (ys.map Fin.val) = false →
      2 ≤ (ys.filter (fun y => y.val%2 == 1)).length → Extra.Solves m A ys) : Grid p m := by
  have hp := prime.pos
  intro w miss odds mult allowed
  obtain ⟨j,hj⟩ := mult
  obtain ⟨c,odd,cp,A,hA,scale⟩ := reader.scale (w j) (miss j) hj
  let s (i : Fin 7) : Point m := ⟨c.val*(w i).val%(8*m),Nat.mod_lt _ (by omega)⟩
  have noP i : ¬p ∣ (s i).val := by
    intro hd
    have h : p ∣ c.val * (w i).val := by
      simpa only [s,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_right pm 8)] using hd
    exact (prime.dvd_mul.mp h).elim cp (miss i)
  have parity i : (Guarded.fold p (s i)).val%2 = (w i).val%2 := by
    rw [reader.parity]
    change (c.val*(w i).val%(8*m))%2 = _
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) m),Nat.mul_mod,odd,one_mul,
      Nat.mod_mod]
  let f (k : Fin 6) := Guarded.fold p (s (j.succAbove k))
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
  have same (k : Fin 6) : vclass (f k).val = vclass (w (j.succAbove k)).val :=
    (reader.cls _).trans (class_mul odd)
  have admiss : limited (ys.map Fin.val) = false := by
    simpa [ys,limited,List.map_ofFn,Function.comp_def,same] using allowed j hj
  obtain ⟨a,anchorGood,others⟩ := solve A hA ys (by simp [ys]) domain admiss ho
  refine ⟨⟨a.val*c.val%(8*m),Nat.mod_lt _ (by omega)⟩,fun i => ?_⟩
  have g : Good m a.val (s i).val := by
    by_cases eq : i = j
    · simpa only [eq,s,scale] using anchorGood
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq eq
      exact reader.undo _ a (others (f k) (List.mem_ofFn.mpr ⟨k,rfl⟩))
  simpa only [Good,s,Nat.mod_mul_mod,Nat.mul_mod_mod,Nat.mul_assoc] using g

#print axioms grid_of_anchors
end LonelyRunner.Seven.Guarded
