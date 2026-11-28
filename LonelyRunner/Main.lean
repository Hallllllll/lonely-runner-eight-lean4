module

public import LonelyRunner.Core

@[expose] public noncomputable section

namespace LonelyRunner

private theorem gap_fract (x : ℝ) : Gap x = min (Int.fract x) (1 - Int.fract x) := by
  rw [Gap, UnitAddCircle.norm_eq, abs_sub_round_eq_min]

private theorem fract_time (t : ℝ) (v : ℕ) : Gap (Int.fract t * v) = Gap (t * v) := by
  have h : Int.fract (Int.fract t * v) = Int.fract (t * v) := by
    apply Int.fract_eq_fract.mpr
    refine ⟨-(⌊t⌋ * (v : ℤ)), ?_⟩
    simp only [Int.fract, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
    ring
  simp only [gap_fract, h]

/-- For a particular tuple the left endpoints of the closed good intervals suffice.
The numerator uses a lap number strictly below the speed, even for a negative input time. -/
theorem endpoint_iff {k : ℕ} (hk : 0 < k) (v : Fin k → ℕ) (hv : ∀ i, 0 < v i) :
    (∃ t : ℝ, ∀ i, 1 / ((k : ℝ) + 1) ≤ Gap (t * v i)) ↔
    ∃ i : Fin k, ∃ a : Fin (v i), ∀ j,
      1 / ((k : ℝ) + 1) ≤ Gap ((((a.val : ℝ) + 1 / ((k : ℝ) + 1)) / v i) * v j) := by
  constructor
  · rintro ⟨t, ht⟩
    let x := Int.fract t
    let d := 1 / ((k : ℝ) + 1)
    have hd : 0 < d := by dsimp [d]; positivity
    have hs (j) : (0 : ℝ) < v j := by exact_mod_cast hv j
    let lap (j : Fin k) := ⌊x * v j⌋
    let left (j : Fin k) := ((lap j : ℝ) + d) / v j
    have bands (j) : (lap j : ℝ) + d ≤ x * v j ∧ x * v j ≤ (lap j : ℝ) + 1 - d := by
      have h : d ≤ Gap (x * v j) := (fract_time t (v j)).symm ▸ ht j
      rw [gap_fract, le_min_iff] at h
      change d ≤ x * v j - (lap j : ℝ) ∧ d ≤ 1 - (x * v j - (lap j : ℝ)) at h
      constructor <;> linarith [h.1, h.2]
    obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ left
      ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    have hnonneg : 0 ≤ lap i :=
      Int.floor_nonneg.mpr (mul_nonneg (Int.fract_nonneg t) (hs i).le)
    have hlt : lap i < (v i : ℤ) := by
      apply Int.floor_lt.mpr
      push_cast
      exact (mul_lt_of_lt_one_left (hs i) (Int.fract_lt_one t))
    have ha : ((lap i).toNat : ℝ) = (lap i : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    refine ⟨i, ⟨(lap i).toNat, by omega⟩, ?_⟩
    intro j
    rw [ha]
    change d ≤ Gap (left i * v j)
    have lower : (lap j : ℝ) + d ≤ left i * v j :=
      (div_le_iff₀ (hs j)).mp (hmax j (Finset.mem_univ _))
    have hi : left i ≤ x := (div_le_iff₀ (hs i)).mpr (bands i).1
    have upper := (mul_le_mul_of_nonneg_right hi (hs j).le).trans (bands j).2
    have hfloor : ⌊left i * v j⌋ = lap j :=
      Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    rw [gap_fract, le_min_iff, Int.fract, hfloor]
    constructor <;> linarith
  · rintro ⟨i, a, ha⟩
    exact ⟨_, ha⟩

/-- Exact integer tests for a supplied rational witness; both endpoints are included. -/
theorem residue_iff (n a b v : ℕ) (hn : 0 < n) (hb : 0 < b) :
    1 / (n : ℝ) ≤ Gap (((a : ℝ) / b) * v) ↔
      b ≤ n * ((a * v) % b) ∧ b ≤ n * (b - (a * v) % b) := by
  have h : Gap (((a : ℝ) / b) * v) =
      (min ((a*v) % b) (b - (a*v) % b) : ℕ) / (b : ℝ) := by
    convert AddCircle.norm_div_natCast (p := (1 : ℝ)) (m := a*v) (n := b) using 1 <;>
      simp [Gap, Nat.cast_mul, div_mul_eq_mul_div, mul_comm]
  rw [h, div_le_div_iff₀ (by exact_mod_cast hn) (by exact_mod_cast hb), one_mul, mul_comm]
  norm_cast
  rcases le_total ((a * v) % b) (b - (a * v) % b) with hle | hle
  · rw [min_eq_left hle]
    exact ⟨fun h => ⟨h, h.trans (Nat.mul_le_mul_left n hle)⟩, And.left⟩
  · rw [min_eq_right hle]
    exact ⟨fun h => ⟨h.trans (Nat.mul_le_mul_left n hle), h⟩, And.right⟩

end LonelyRunner
