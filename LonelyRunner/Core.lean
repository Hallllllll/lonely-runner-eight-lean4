module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section

namespace LonelyRunner

/-- Distance from a real coordinate to the nearest integer in the unit circle. -/
def Gap (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

theorem gap_ge_iff (x d : ℝ) : d ≤ Gap x ↔ ∀ z : ℤ, d ≤ |x - z| := by
  rw [Gap, UnitAddCircle.norm_eq]
  exact ⟨fun h z => h.trans (round_le x z), fun h => h (round x)⟩

/-- There are k moving speeds and one stationary observer. Repeated speeds are allowed. -/
def Holds (k : ℕ) : Prop :=
  ∀ v : Fin k → ℕ, (∀ i, 0 < v i) →
    ∃ t : ℝ, ∀ i, 1 / ((k : ℝ) + 1) ≤ Gap (t * v i)

def Conjecture : Prop := ∀ k : ℕ, 0 < k → Holds k

abbrev FourteenRunners : Prop := Holds 13

/-- The canonical tuple 1 through k defeats every strictly stronger threshold. -/
theorem sharpness {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ∃ i : Fin k, Gap (t * ((i.val + 1 : ℕ) : ℝ)) ≤ 1 / ((k : ℝ) + 1) := by
  obtain ⟨j, hj, hjk, H⟩ := Real.exists_nat_abs_mul_sub_round_le t hk
  refine ⟨⟨j - 1, by omega⟩, ?_⟩
  have hj' : j - 1 + 1 = j := by omega
  simpa only [Gap, UnitAddCircle.norm_eq, hj', mul_comm t] using H

theorem sharpness_strict {k : ℕ} (hk : 0 < k) {d : ℝ} (hd : 1 / ((k : ℝ) + 1) < d) :
    ¬ ∃ t : ℝ, ∀ i : Fin k, d ≤ Gap (t * ((i.val + 1 : ℕ) : ℝ)) := by
  rintro ⟨t, ht⟩
  obtain ⟨i, hi⟩ := sharpness hk t
  exact hd.not_ge ((ht i).trans hi)

theorem twoRunners : Holds 1 := by
  intro v hv
  have hv' : (v 0 : ℝ) ≠ 0 := by exact_mod_cast (hv 0).ne'
  refine ⟨(1 / 2) / v 0, ?_⟩
  intro i
  fin_cases i
  convert (ge_of_eq (AddCircle.norm_half_period_eq (1 : ℝ))) using 1 <;>
    norm_num [Gap, div_mul_cancel₀ _ hv']

end LonelyRunner
