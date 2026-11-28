import EightSpec
import SevenCompletion

namespace LonelyRunner

theorem eight_unconditional (v : Fin 7 → ℕ+) :
    ∃ t : ℝ, ∀ i, 1 / 8 ≤ Gap (t * ((v i : ℕ) : ℝ)) :=
  holds_seven_iff_positive.mp seven_grid_campaign_complete v

#print axioms eight_unconditional

end LonelyRunner
