module

public import LonelyRunner.Main

@[expose] public noncomputable section

namespace LonelyRunner

/-- Every denominator up to the runner count must divide some speed of a counterexample. -/
theorem forcedFactor {k : ℕ} (v : Fin k → ℕ)
    (bad : ¬ ∃ t : ℝ, ∀ i, 1 / ((k : ℝ) + 1) ≤ Gap (t * v i))
    {d : ℕ} (hd : 0 < d) (hdk : d ≤ k+1) : ∃ i, d ∣ v i := by
  by_contra! h
  apply bad
  refine ⟨1 / (d : ℝ), fun i => ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using
    (residue_iff (k+1) 1 d (v i) (by omega) hd).mpr (by
      simp only [one_mul]
      have hr := Nat.mod_lt (v i) hd
      have hs : (v i) % d ≠ 0 := fun hz => h i (Nat.dvd_of_mod_eq_zero hz)
      exact ⟨hdk.trans (Nat.le_mul_of_pos_right _ (by omega)),
        hdk.trans (Nat.le_mul_of_pos_right _ (by omega))⟩)

/-- Rosenfeld's forced divisor at the 14-runner threshold, for both the LCM and product. -/
theorem forced360360 (v : Fin 13 → ℕ)
    (bad : ¬ ∃ t : ℝ, ∀ i, 1 / 14 ≤ Gap (t * v i)) :
    360360 ∣ Finset.univ.lcm v ∧ 360360 ∣ ∏ i, v i := by
  have h : ¬ ∃ t : ℝ, ∀ i, 1 / ((13 : ℝ) + 1) ≤ Gap (t * v i) := by norm_num at *; exact bad
  let D : Finset ℕ := {8, 9, 5, 7, 11, 13}
  have each (d : ℕ) (hd : d ∈ D) : ∃ i, d ∣ v i := by
    apply forcedFactor v h
    all_goals simp [D] at hd; omega
  have val : D.lcm id = 360360 := by decide
  rw [← val]
  constructor
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨i, hi⟩ := each d hd
    exact hi.trans (Finset.dvd_lcm (Finset.mem_univ i))
  · apply Finset.lcm_dvd
    intro d hd
    obtain ⟨i, hi⟩ := each d hd
    exact hi.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i))

/-- A fixed schedule of m arbitrary real times fails even for a block of k consecutive
positive speeds. The first speed can be chosen at most (k+1)^m. -/
theorem fixed_schedule_obstruction {k m : ℕ} (hk : 0 < k) (time : Fin m → ℝ) :
    ∃ b : ℕ, 0 < b ∧ b ≤ (k+1)^m ∧
      ∀ j : Fin m, ∃ i : Fin k, Gap (time j * (b + i.val : ℕ)) < 1 / ((k : ℝ) + 1) := by
  obtain ⟨z, b, hb, hsize, hz⟩ :=
    Real.exists_pi_nat_abs_mul_sub_lt (n := k+1) time (by omega)
  refine ⟨b, hb, hsize, fun j => ⟨⟨0, hk⟩, ?_⟩⟩
  simpa only [Nat.add_zero, Gap, UnitAddCircle.norm_eq, Nat.cast_add, Nat.cast_one, mul_comm (time j)]
    using (round_le ((b : ℝ) * time j) (z j)).trans_lt (hz j)

end LonelyRunner
