module

public import LonelyRunner.Gates
public import Mathlib.Analysis.MeanInequalities

@[expose] public section
namespace LonelyRunner

/-- The 111 primes in the full archival list, in increasing order. -/
def archiveGates : List ℕ := lowGates ++ [521, 523, 541] ++ highGates

private theorem listLcm_dvd (ps : List ℕ) {P : ℕ} (h : ∀ p ∈ ps, p ∣ P) :
    ps.foldr Nat.lcm 1 ∣ P := by
  induction ps with
  | nil => exact one_dvd _
  | cons p ps ih =>
    exact Nat.lcm_dvd (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

private theorem amgm13 (v : Fin 13 → ℕ) :
    13^13 * (∏ i, v i) ≤ (∑ i, v i)^13 := by
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 13 => (1:ℝ))
    (fun i => (v i : ℝ)) (by simp) (by norm_num) (by intros; positivity)
  simp at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intros; positivity)) _) h 13
  have cancel := Real.rpow_inv_natCast_pow (x := ∏ i, (v i : ℝ)) (n := 13)
    (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at cancel
  simp only [one_div] at cancel
  rw [cancel, div_pow] at hpow
  have hnum := (le_div_iff₀ (by positivity)).1 hpow
  rw [mul_comm] at hnum
  exact_mod_cast hnum

set_option maxRecDepth 16384 in
/-- Inside the MSS sum cutoff, every positive 13-tuple misses an archived prime
in its speed product. This arithmetic reduction does not require a runner hypothesis. -/
theorem missing_gate_of_sum (v : Fin 13 → ℕ) (hv : ∀ i, 0 < v i)
    (hs : ∑ i, v i ≤ 91^12) : ∃ p ∈ archiveGates, ¬ p ∣ ∏ i, v i := by
  by_contra! hall
  have hp := Nat.le_of_dvd (Finset.prod_pos (fun i _ => hv i)) (listLcm_dvd archiveGates hall)
  have bound : 13^13 * (archiveGates.foldr Nat.lcm 1) ≤ (91^12)^13 :=
    (Nat.mul_le_mul_left _ hp).trans ((amgm13 v).trans (Nat.pow_le_pow_left hs 13))
  have strict : (91^12)^13 < 13^13 * (archiveGates.foldr Nat.lcm 1) := by decide
  exact strict.not_ge bound

end LonelyRunner
