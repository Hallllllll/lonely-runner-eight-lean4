import EGSevenCharge
namespace LonelyRunner.EightGeometry

def few (xs : List Nat) : Bool :=
  (!xs.contains 2 && xs.countP (· < 4) < 4) || (!xs.contains 4 && xs.countP (· < 8) < 4)

private theorem count_sum {n : Nat} (f : Fin n→Nat) (t : Nat) :
    (List.ofFn f).countP (·<t)=∑ i,if f i<t then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.countP_cons,Fin.sum_univ_succ,ih]
    simp only [decide_eq_true_eq]; omega

private theorem lookup : ∀ r : Fin 8,
    ((r.val.gcd 8≠2) → charge8 4 r.val=(if r.val.gcd 8<4 then 1 else 0)) ∧
    ((r.val.gcd 8≠4) → charge8 8 r.val=2*(if r.val.gcd 8<8 then 1 else 0)) := by decide +kernel

theorem seven_of_few (v : Fin 7→Nat) (hv : ∀ i,0<v i) (j : Fin 7) (eight : 8∣v j)
    (odd : ∃ i,¬2∣v i)
    (test : few (List.ofFn fun k : Fin 6 => ((v (j.succAbove k))%8).gcd 8)=true) :
    ∃ t : ℝ,∀ i,1/8≤Gap (t*v i) := by
  let f (k : Fin 6) := ((v (j.succAbove k))%8).gcd 8
  change few (List.ofFn f)=true at test
  simp only [few,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,
    count_sum] at test
  have base := Nat.mod_eq_zero_of_dvd eight
  obtain ⟨i,hi⟩ := odd
  rcases test with ⟨no,num⟩|⟨no,num⟩
  · apply seven_charge_of_row (q:=4) (d:=8) (by decide) (by decide) v hv ⟨i,fun h => hi (dvd_trans (by decide : 2∣4) h)⟩
    have each (k : Fin 6) : charge8 4 (v (j.succAbove k)%8)=(if f k<4 then 1 else 0) := by
      apply (lookup ⟨_,Nat.mod_lt _ (by decide)⟩).1
      intro eq
      have mem : 2∈List.ofFn f := List.mem_ofFn.mpr ⟨k,eq⟩
      have yes := List.contains_iff_mem.mpr mem
      simp_all
    rw [Fin.sum_univ_succAbove _ j]
    simpa only [base,show charge8 4 0=0 by decide,zero_add,each] using num
  · apply seven_charge_of_row (q:=8) (d:=8) (by decide) (by decide) v hv ⟨i,fun h => hi (dvd_trans (by decide : 2∣8) h)⟩
    have each (k : Fin 6) : charge8 8 (v (j.succAbove k)%8)=2*(if f k<8 then 1 else 0) := by
      apply (lookup ⟨_,Nat.mod_lt _ (by decide)⟩).2
      intro eq
      have mem : 4∈List.ofFn f := List.mem_ofFn.mpr ⟨k,eq⟩
      have yes := List.contains_iff_mem.mpr mem
      simp_all
    rw [Fin.sum_univ_succAbove _ j]
    simp only [base,show charge8 8 0=0 by decide,zero_add,each,←Finset.mul_sum]
    omega
#print axioms seven_of_few
end LonelyRunner.EightGeometry
