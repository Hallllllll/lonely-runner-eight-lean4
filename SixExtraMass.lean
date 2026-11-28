import GridDivisor

namespace LonelyRunner.Seven.Auxiliary
open EightGeometry

theorem six_extra_divisors
    (p11 : Guarded.Grid 11 44) (p13 : Extra.DoubleGrid 13)
    (p19 : Guarded.Grid 19 38)
    (p23 : Extra.DoubleGrid 23) (p29 : Extra.DoubleGrid 29) (p41 : Extra.DoubleGrid 41) :
    ExtraDivisor (11*13*19*23*29*41) := by
  intro v hv prim inj bad odd eight
  have forced (q m : ℕ) (hm : 0 < m) (div : q ∣ m) (g : Guarded.Grid q m) :
      q ∣ ∏ i,v i := divisor_of_grid hm div g v hv prim inj bad odd eight
  let factors : List ℕ := [11,13,19,23,29,41]
  have fold_dvd (xs : List ℕ) (h : ∀ q ∈ xs, q ∣ ∏ i,v i) :
      xs.foldr Nat.lcm 1 ∣ ∏ i,v i := by
    induction xs with
    | nil => exact one_dvd _
    | cons a xs ih => exact Nat.lcm_dvd (h a (by simp)) (ih (fun q hq => h q (by simp [hq])))
  have eq : 11*13*19*23*29*41 = factors.foldr Nat.lcm 1 := by decide +kernel
  rw [eq]
  apply fold_dvd
  intro q mem
  simp only [factors,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact forced _ _ (by decide) (by decide) p11
  · exact forced _ _ (by decide) (by decide) (weaken_double p13)
  · exact forced _ _ (by decide) (by decide) p19
  · exact forced _ _ (by decide) (by decide) (weaken_double p23)
  · exact forced _ _ (by decide) (by decide) (weaken_double p29)
  · exact forced _ _ (by decide) (by decide) (weaken_double p41)

#print axioms six_extra_divisors
end LonelyRunner.Seven.Auxiliary
