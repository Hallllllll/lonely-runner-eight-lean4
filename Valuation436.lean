import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Mathlib 4.36 states its arithmetic lemmas using multiplicity.
The finite searches use the computable natural-number valuation. -/
namespace Research07.Valuation

theorem pow_dvd_iff {p k n : ℕ} (hp : p ≠ 1) (hn : n ≠ 0) :
    p ^ k ∣ n ↔ k ≤ padicValNat p n := by
  simpa only [Nat.padicValNat_def] using Nat.pow_dvd_iff_le_multiplicity (k := k) hp hn

theorem base_pow_mul {p n : ℕ} (hp : 1 < p) (hn : n ≠ 0) (k : ℕ) :
    padicValNat p (p^k*n) = padicValNat p n + k := by
  simpa only [Nat.padicValNat_def] using multiplicity_base_pow_mul hp hn k

@[simp] theorem zero (p : ℕ) : padicValNat p 0 = 0 := by simp [Nat.padicValNat_def]

theorem mul {p a b : ℕ} [Fact p.Prime] (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a*b) = padicValNat p a + padicValNat p b := by
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_mul (p := p) ha hb

theorem prime_pow {p : ℕ} [Fact p.Prime] (n : ℕ) : padicValNat p (p^n) = n := by
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_prime_pow (p := p) n

theorem zero_of_not_dvd {p n : ℕ} (hn : ¬ p ∣ n) : padicValNat p n = 0 := by
  simpa only [Nat.padicValNat_def] using multiplicity_eq_zero_of_not_dvd hn

theorem eq_zero_iff {p n : ℕ} : padicValNat p n = 0 ↔ p = 1 ∨ n = 0 ∨ ¬p ∣ n := by
  simpa only [Nat.padicValNat_def] using Nat.multiplicity_eq_zero_iff (p := p) (n := n)

end Research07.Valuation
