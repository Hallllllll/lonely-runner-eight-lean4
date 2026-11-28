import LonelyRunner.Core

namespace LonelyRunner

/-- The seven moving speeds are positive integers, with repetitions allowed. -/
theorem holds_seven_iff_positive :
    Holds 7 ↔ ∀ v : Fin 7 → ℕ+, ∃ t : ℝ, ∀ i,
      1 / 8 ≤ Gap (t * ((v i : ℕ) : ℝ)) := by
  constructor
  · intro h v
    convert h (fun i => (v i : ℕ)) (fun i => (v i).property) using 1 <;> norm_num
  · intro h v hv
    convert h (fun i => (⟨v i, hv i⟩ : ℕ+)) using 1 <;> norm_num

/-- The seven consecutive speeds attain the upper obstruction to any larger gap. -/
theorem eight_strict_gap_impossible {d : ℝ} (hd : 1 / 8 < d) :
    ¬ ∃ t : ℝ, ∀ i : Fin 7, d ≤ Gap (t * ((i.val + 1 : ℕ) : ℝ)) := by
  apply sharpness_strict (k := 7) (by decide)
  norm_num at *
  exact hd

#print axioms holds_seven_iff_positive
#print axioms eight_strict_gap_impossible

end LonelyRunner
