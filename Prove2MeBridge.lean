import Eight
import Definitions.Def_LonelyRunnerConjecture_Defs

namespace LonelyRunnerConjecture

/-- The unit-circle norm agrees with the platform's fractional-part distance. -/
private theorem gap_eq_distToNearestInt (x : ℝ) :
    LonelyRunner.Gap x = distToNearestInt x := by
  rw [LonelyRunner.Gap, distToNearestInt, UnitAddCircle.norm_eq, abs_sub_round_eq_min]

/-- Rosenfeld's eight-runner theorem in the Prove2Me finite-set formulation. -/
theorem rosenfeld_eight_runners : LRC 7 := by
  intro S hcard hpos
  let e : Fin 7 ≃ S := (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let speeds (i : Fin 7) : ℕ+ := ⟨(e i).val, hpos _ (e i).property⟩
  obtain ⟨t, ht⟩ := LonelyRunner.eight_unconditional speeds
  refine ⟨t, fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨v, hv⟩
  have h := ht i
  change 1 / 8 ≤ LonelyRunner.Gap (t * ((e i).val : ℝ)) at h
  rw [hi] at h
  rw [gap_eq_distToNearestInt] at h
  convert h using 1
  norm_num

#print axioms rosenfeld_eight_runners
end LonelyRunnerConjecture
