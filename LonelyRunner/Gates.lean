module

public import LonelyRunner.Sieve
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LonelyRunner

/-- First 57 archived 14-runner gates in increasing order. -/
def lowGates : List ℕ :=
  [83, 139, 167, 181, 191, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
    281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
    401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509]

/-- Largest 51 of the 111 archived 14-runner gates, in increasing order. -/
def highGates : List ℕ :=
  [547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653,
    659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787,
    797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877]

/-- Include the unconditional forced factor, allowing overlap in supplied divisors. -/
def gateMass (ps : List ℕ) : ℕ := ps.foldr Nat.lcm 360360

private theorem mass_dvd (ps : List ℕ) {P : ℕ} (hD : 360360 ∣ P)
    (h : ∀ p ∈ ps, p ∣ P) : gateMass ps ∣ P := by
  induction ps with
  | nil => exact hD
  | cons p ps ih =>
    exact Nat.lcm_dvd (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 2048 in
/-- The integer comparisons needed for the small-prime and few-prime choices,
and the strongest rejected competitor for each optimization. -/
theorem gate_comparisons :
    lowGates.length = 57 ∧ highGates.length = 51 ∧
    2^985 ≤ (gateMass lowGates)^2 ∧ 2^985 ≤ (gateMass highGates)^2 ∧
    gateMass (lowGates.take 56) < 2^492 ∧ gateMass (highGates.drop 1) < 2^492 := by
  decide

private theorem lower_log {P : ℕ} (h : 2^985 ≤ P^2) : 341.031991 < Real.log P := by
  have hc : (2:ℝ)^985 ≤ (P:ℝ)^2 := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^985) hc
  rw [Real.log_pow, Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

theorem upper_log {P : ℕ} (h : P < 2^492) (hp : 0 < P) : Real.log P < 341.031991 := by
  have hl := Real.log_lt_log (by exact_mod_cast hp : (0:ℝ) < P)
    (show (P:ℝ) < 2^492 by exact_mod_cast h)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_lt_d9]

/-- Explicit sufficient hypotheses for the arithmetic end of the fourteen-runner proof.
The projected-lattice estimate and the modular gate implications are inputs. -/
theorem fourteen_of_gates (v : Fin 13 → ℕ) (hv : ∀ i, 0 < v i)
    (flag : Real.log (∏ i, v i : ℕ) < 341.031991)
    (gates : (∀ p ∈ lowGates, p ∣ ∏ i, v i) ∨ (∀ p ∈ highGates, p ∣ ∏ i, v i)) :
    ∃ t : ℝ, ∀ i, 1 / 14 ≤ Gap (t * v i) := by
  by_contra bad
  have hD := (forced360360 v bad).2
  have hp : 0 < ∏ i, v i := Finset.prod_pos (fun i _ => hv i)
  have useMass (ps : List ℕ) (hm : 2^985 ≤ (gateMass ps)^2) (hg : ∀ p ∈ ps, p ∣ ∏ i, v i) :
      False := by
    have hle := Nat.le_of_dvd hp (mass_dvd ps hD hg)
    exact flag.not_ge (lower_log (hm.trans (Nat.pow_le_pow_left hle 2))).le
  rcases gates with h | h
  · exact useMass lowGates gate_comparisons.2.2.1 h
  · exact useMass highGates gate_comparisons.2.2.2.1 h

end LonelyRunner
