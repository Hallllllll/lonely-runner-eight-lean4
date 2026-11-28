import EGSpread
namespace LonelyRunner.EightGeometry
open Seven Staircase
abbrev TwoOdd (v : I→Nat) := ∃ j k,j≠k ∧ ¬2∣v j ∧ ¬2∣v k
abbrev HasEight (v : I→Nat) := ∃ i,8∣v i
def ExtraDivisor (D : Nat) := ∀ v : I→Nat, (∀ i,0<v i) → Primitive v → Function.Injective v →
  Fails v → TwoOdd v → HasEight v → D∣∏ i,v i

/-- Receives all structural data on the very same counterexample returned by seven_obstruction. -/
theorem of_mass_with_shape (D : Nat) (ps : List Nat) (pos : ∀ p∈ps,0<p)
    (extra : ExtraDivisor D)
    (mass : 33554432^7 < (16*7^6) * (840::D::ps).foldr Nat.lcm 1)
    (grids : ∀ p∈ps,GridCloses p) : Holds 7 := by
  by_contra fail
  obtain ⟨v,hv,prim,inj,_,bad,odd,eight,_⟩ := seven_obstruction fail
  have div : (840::D::ps).foldr Nat.lcm 1 ∣ ∏ i,v i := by
    apply lcmDvd
    intro q h; rcases List.mem_cons.mp h with rfl|h
    · exact forced bad
    rcases List.mem_cons.mp h with rfl|h
    · exact extra _ hv prim inj bad odd eight
    by_contra nd
    apply bad
    exact useGrid (pos _ h) _ (fun i dv => nd (dv.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i))))
      odd eight (grids _ h)
  exact mass.not_ge ((Nat.mul_le_mul_left _ (Nat.le_of_dvd (Finset.prod_pos (fun i _ => hv i)) div)).trans
    (spread_product v hv prim bad))

theorem of_first23 (g : ∀ p∈primes.take 23,GridCloses p) : Holds 7 :=
  of_mass_with_shape 1 _ (by decide) (fun _ _ _ _ _ _ _ => one_dvd _) (by decide) g

theorem first19_with_seven_small (extra : ExtraDivisor (11*13*17*19*23*29*41))
    (g : ∀ p∈primes.take 19,GridCloses p) : Holds 7 :=
  of_mass_with_shape _ _ (by decide) extra (by decide) g

theorem first18_mass_short : (16*7^6)*(840::(11*13*17*19*23*29*41)::primes.take 18).foldr Nat.lcm 1
    < 33554432^7 := by decide

#print axioms of_mass_with_shape
#print axioms first19_with_seven_small
#print axioms first18_mass_short
end LonelyRunner.EightGeometry
