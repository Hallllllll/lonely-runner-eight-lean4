import ExtraReader
import GuardReader
import EGFew
import EGMass

namespace LonelyRunner.Seven.Auxiliary
open EightGeometry

theorem weaken_double {p : ℕ} (cert : Extra.DoubleGrid p) : Guarded.Grid p (2*p) := by
  intro w miss odd eight _
  exact cert w miss odd eight

/-- A certified grid forces p to divide the speed product of an actual real counterexample. -/
theorem divisor_of_grid {p m : ℕ} (hm : 0 < m) (pm : p ∣ m) (grid : Guarded.Grid p m) :
    ExtraDivisor p := by
  intro v hv _ _ bad odd eight
  by_contra nd
  have miss (i) : ¬p ∣ v i := fun h => nd (h.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  let w (i : Fin 7) : CoverTree.Point m := ⟨v i % (8*m),Nat.mod_lt _ (by omega)⟩
  have div d (hd : d ∣ 8*m) (i : Fin 7) : d ∣ (w i).val ↔ d ∣ v i := by
    simp only [w,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hd]
  obtain ⟨j,k,ne,hj,hk⟩ := odd
  obtain ⟨l,hl⟩ := eight
  have d2 : 2 ∣ 8*m := dvd_mul_of_dvd_left (by decide : 2 ∣ 8) m
  have d8 : 8 ∣ 8*m := dvd_mul_right 8 m
  have ok (i : Fin 7) (mult : 8 ∣ (w i).val) :
      Guarded.limited (List.ofFn fun b : Fin 6 => (w (i.succAbove b)).val) = false := by
    cases eq : Guarded.limited (List.ofFn fun b : Fin 6 => (w (i.succAbove b)).val) with
    | false => rfl
    | true =>
      exfalso
      apply bad
      apply seven_of_few v hv i ((div 8 d8 i).mp mult) ⟨j,hj⟩
      simpa only [Guarded.limited, Guarded.vclass, Guarded.few, EightGeometry.few,
        List.map_ofFn,Function.comp_def,w,Nat.mod_mod_of_dvd _ d8] using eq
  obtain ⟨a,ha⟩ := grid w (fun i h => miss i ((div p (dvd_mul_of_dvd_right pm 8) i).mp h))
    ⟨j,k,ne,fun h => hj ((div 2 d2 j).mp h),fun h => hk ((div 2 d2 k).mp h)⟩
    ⟨l,(div 8 d8 l).mpr hl⟩ ok
  apply bad
  refine ⟨a.val / (8*m : ℕ),fun i => ?_⟩
  apply (residue_iff 8 a.val (8*m) (v i) (by decide) (by omega)).mpr
  have h := ha i
  simp only [Good,w,Nat.mul_mod_mod] at h
  omega

#print axioms divisor_of_grid
end LonelyRunner.Seven.Auxiliary
