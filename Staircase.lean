module

public import LonelyRunner.Core
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Pi

@[expose] public noncomputable section
namespace LonelyRunner.Staircase

/-- A digital line has a vertex of each coordinate sum, even at tied crossings. -/
private theorem vertex {n : ℕ} [NeZero n] (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (k : ℕ) : ∃ x : Fin n → ℕ, ∃ t : ℝ, ∑ i, x i = k ∧
      ∀ i, (x i : ℝ) ≤ t * v i ∧ t * v i ≤ (x i : ℝ) + 1 := by
  classical
  induction k with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x, t, hx, ht⟩ := ih
    let next (i : Fin n) := ((x i : ℝ) + 1) / v i
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ next Finset.univ_nonempty
    have pos i : (0 : ℝ) < v i := by exact_mod_cast hv i
    have mono : t ≤ next j := (le_div_iff₀ (pos j)).mpr (ht j).2
    have hit : next j * v j = (x j : ℝ) + 1 := div_mul_cancel₀ _ (pos j).ne'
    refine ⟨fun i => x i + if i = j then 1 else 0, next j, ?_, ?_⟩
    · simp [Finset.sum_add_distrib, hx]
    · intro i
      by_cases h : i = j
      · subst i
        simp [hit]
      · simp only [ite_eq_right h, add_zero]
        exact ⟨(ht i).1.trans (mul_le_mul_of_nonneg_right mono (pos i).le),
          (le_div_iff₀ (pos i)).mp (hj i (Finset.mem_univ _))⟩

def Primitive {n : ℕ} (v : Fin n → ℕ) :=
  ∀ q : ℕ, (∀ i, q ∣ v i) → q ≤ 1

private theorem integerScale {n : ℕ} [NeZero n] (v : Fin n → ℕ)
    (hv : ∀ i, 0 < v i) (prim : Primitive v) (z : Fin n → ℤ) (a : ℝ)
    (h : ∀ i, a * v i = (z i : ℝ)) : ∃ b : ℤ, a = b := by
  let g := Finset.univ.gcd (fun i => (v i : ℤ))
  have hd i : g ∣ (v i : ℤ) := Finset.gcd_dvd (Finset.mem_univ i)
  have hg : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd ..)
  have cast : (g.toNat : ℤ) = g := Int.toNat_of_nonneg hg
  have hle := prim g.toNat fun i => by
    exact_mod_cast (show (g.toNat : ℤ) ∣ (v i : ℤ) by rw [cast]; exact hd i)
  have hn : g ≠ 0 := by
    intro h0
    have hbad := hd 0
    rw [h0, zero_dvd_iff] at hbad
    exact (Nat.cast_ne_zero.mpr (hv 0).ne') hbad
  have g1 : g = 1 := by omega
  obtain ⟨c, hc⟩ := Finset.univ.gcd_eq_sum_mul (fun i => (v i : ℤ))
  change g = _ at hc
  rw [g1] at hc
  have hr : ∑ i, (v i : ℝ) * c i = 1 := by exact_mod_cast hc.symm
  refine ⟨∑ i, z i * c i, ?_⟩
  calc
    a = a * (∑ i, (v i : ℝ) * c i) := by rw [hr, mul_one]
    _ = _ := by simp [Finset.mul_sum, ← mul_assoc, h]

/-- The counting step uses the sum of the speeds. Both faces of the unit
coordinate error interval are permitted, so simultaneous grid hits cause no loss. -/
theorem shortDirection {n Q : ℕ} [NeZero n] (v : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (prim : Primitive v) (hQ : 0 < Q) (large : Q ^ n < Q * ∑ i, v i) :
    ∃ z : Fin n → ℤ, (¬ ∃ b : ℝ, ∀ i, b * v i = (z i : ℝ)) ∧
      ∃ c : ℝ, ∀ i, |(z i : ℝ) - c * v i| ≤ 1 / Q := by
  classical
  choose x t hx ht using vertex v hv
  let S := ∑ i, v i
  let box (k : Fin (Q*S)) (i : Fin n) : Fin Q := ⟨x k.val i % Q, Nat.mod_lt _ hQ⟩
  obtain ⟨k, l, hkl, eqbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simpa [S] using large)
  let z (i : Fin n) : ℤ := ((x k.val i / Q : ℕ) : ℤ) - ((x l.val i / Q : ℕ) : ℤ)
  have diff i : (x k.val i : ℤ) - x l.val i = (Q : ℤ) * z i := by
    have he : x k.val i % Q = x l.val i % Q := congrArg Fin.val (congrFun eqbox i)
    have h1 := Nat.mod_add_div (x k.val i) Q
    have h2 := Nat.mod_add_div (x l.val i) Q
    rw [he] at h1
    have heq : x k.val i + Q * (x l.val i / Q) =
        x l.val i + Q * (x k.val i / Q) := by omega
    have hz := (show (x k.val i : ℤ) + (Q : ℤ) * (x l.val i / Q : ℕ) =
        x l.val i + (Q : ℤ) * (x k.val i / Q : ℕ) by exact_mod_cast heq)
    dsimp [z]
    linarith
  refine ⟨z, ?_, (t k.val - t l.val) / Q, fun i => ?_⟩
  · rintro ⟨b, hb⟩
    obtain ⟨m, rfl⟩ := integerScale v hv prim z b hb
    have coord i : (x k.val i : ℤ) - x l.val i = ((Q:ℤ)*m) * v i := by
      have hm : m * (v i : ℤ) = z i := by exact_mod_cast hb i
      rw [diff, ← hm, mul_assoc]
    have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => coord i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at total
    have hz : (k.val : ℤ) - l.val = ((Q : ℤ)*m)*S := by
      simpa only [← Nat.cast_sum, hx, S] using total
    have hperiod : (k.val : ℤ) - l.val = ((Q*S : ℕ) : ℤ) * m := by
      push_cast
      linear_combination hz
    have hk : (k.val : ℤ) < ((Q*S : ℕ) : ℤ) := by exact_mod_cast k.isLt
    have hl : (l.val : ℤ) < ((Q*S : ℕ) : ℤ) := by exact_mod_cast l.isLt
    have hp : (0 : ℤ) ≤ ((Q*S : ℕ) : ℤ) := by positivity
    rcases lt_trichotomy m 0 with hm | hm | hm
    · have := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega) hp
      simp only [mul_neg_one] at this
      omega
    · apply hkl
      apply Fin.ext
      subst m
      exact_mod_cast (sub_eq_zero.mp (by simpa using hperiod : (k.val : ℤ) - l.val = 0))
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega) hp
      rw [mul_one] at this
      omega
  · have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
    have hd : (x k.val i : ℝ) - x l.val i = (Q:ℝ) * z i := by exact_mod_cast diff i
    have e : (z i : ℝ) - (t k.val - t l.val) / Q * v i =
        (((x k.val i : ℝ) - x l.val i) - (t k.val - t l.val) * v i) / Q := by
      rw [hd]
      field_simp
      <;> ring
    rw [e, abs_div, abs_of_pos hq]
    apply div_le_div_of_nonneg_right _ hq.le
    rw [abs_le]
    constructor <;> linarith [(ht k.val i).1, (ht k.val i).2, (ht l.val i).1, (ht l.val i).2]

end LonelyRunner.Staircase
