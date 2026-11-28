module

public import LonelyRunner.Sieve

@[expose] public noncomputable section
namespace LonelyRunner

/-- A denominator dividing all but one speed lets the same near-witness be
repaired by a single shift. In particular q=2 and q=7 work for 14 runners. -/
theorem repair_one_exception {k n q : ℕ} (v : Fin k → ℕ) (j : Fin k)
    (hq : 0 < q) (hn : 2*q ≤ n) (hj : ¬ q ∣ v j)
    (hd : ∀ i, i ≠ j → q ∣ v i) (t : ℝ)
    (ht : ∀ i, i ≠ j → 1 / (n:ℝ) ≤ Gap (t * v i)) :
    ∃ s ∈ ({t, t + 1 / (q:ℝ)} : Set ℝ), ∀ i, 1 / (n:ℝ) ≤ Gap (s * v i) := by
  have Q : (0:ℝ) < q := by exact_mod_cast hq
  have N : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have H : (2:ℝ)*q ≤ n := by exact_mod_cast hn
  by_cases ok : 1 / (n:ℝ) ≤ Gap (t * v j)
  · refine ⟨t, by simp, fun i => ?_⟩
    by_cases e : i = j
    · simpa [e] using ok
    · exact ht i e
  refine ⟨t + 1 / (q:ℝ), by simp, fun i => ?_⟩
  by_cases e : i = j
  · subst i
    have away : 1 / (q:ℝ) ≤ Gap ((1 / (q:ℝ)) * v j) := by
      have iff := residue_iff q 1 q (v j) hq hq
      simp only [Nat.cast_one] at iff
      apply iff.mpr
      simp only [one_mul]
      have r := Nat.mod_lt (v j) hq
      have nz : v j % q ≠ 0 := fun hz => hj (Nat.dvd_of_mod_eq_zero hz)
      exact ⟨Nat.le_mul_of_pos_right _ (by omega), Nat.le_mul_of_pos_right _ (by omega)⟩
    have tri : Gap ((1 / (q:ℝ))*v j) ≤ Gap ((t + 1 / (q:ℝ))*v j) + Gap (t*v j) := by
      unfold Gap
      have E : (1 / (q:ℝ)) * v j = (t + 1 / (q:ℝ))*v j - t*v j := by ring
      rw [E, QuotientAddGroup.mk_sub]
      exact norm_sub_le _ _
    have sep : 2 / (n:ℝ) ≤ 1 / (q:ℝ) := (div_le_div_iff₀ N Q).mpr (by linarith)
    have dbl : 2 / (n:ℝ) = 1/n + 1/n := by ring
    rw [dbl] at sep
    linarith [lt_of_not_ge ok]
  · obtain ⟨a, ha⟩ := hd i e
    have shift : (t + 1 / (q:ℝ)) * v i = t * v i + (a:ℝ) := by
      rw [add_mul, ha, Nat.cast_mul]
      field_simp
    rw [shift]
    apply (gap_ge_iff _ _).mpr
    intro z
    have orig := (gap_ge_iff _ _).mp (ht i e) (z - (a : ℤ))
    push_cast at orig
    convert orig using 2
    ring

end LonelyRunner
