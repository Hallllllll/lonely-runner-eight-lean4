import Eight
import BaseFive
import SixBase
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.NumberTheory.Real.Irrational

/-! The real-speed reduction for eight runners. Rationally commensurate
velocities use exact rescaling. In the other case two opposite, nonzero
phase errors reduce the dimension and leave room for rounding the time. -/

noncomputable section
namespace LonelyRunner
namespace RealReduction

private def RealRelative (k : ℕ) : Prop :=
  ∀ v : Fin k → ℝ, (∀ i, 0 < v i) →
    ∃ t : ℝ, ∀ i, 1 / ((k : ℝ) + 1) ≤ Gap (t * v i)

private theorem gap_mul_abs (t v : ℝ) : Gap (t * |v|) = Gap (t * v) := by
  rcases le_total 0 v with hp | hn
  · rw [abs_of_nonneg hp]
  · simp [abs_of_nonpos hn, Gap]


/-- Clear the denominators of finitely many positive rational multiples of one speed. -/
private theorem clear_denominators {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (x : ℝ) (hx : 0 < x) (q : Fin k → ℚ) (hq : ∀ i, v i = (q i : ℝ) * x) :
    ∃ c : ℝ, 0 < c ∧ ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ ∀ i, v i = c * w i := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).pos
  have hdvd (i : Fin k) : (q i).den ∣ D :=
    Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  choose m hm using hdvd
  have hnum (i : Fin k) : 0 < (q i).num := by
    apply Rat.num_pos.mpr
    have hp := hv i
    rw [hq i] at hp
    exact Rat.cast_pos.mp ((mul_pos_iff_of_pos_right hx).mp hp)
  refine ⟨x / D, div_pos hx (by exact_mod_cast hD),
    fun i => (q i).num.toNat * m i, ?_, ?_⟩
  · intro i
    have hn := hnum i
    apply Nat.mul_pos (by omega)
    by_contra! he
    exact hD.ne' (by simpa [show m i = 0 by omega] using hm i)
  · intro i
    have hcast : ((q i).num.toNat : ℝ) = (q i).num := by
      exact_mod_cast Int.toNat_of_nonneg (hnum i).le
    have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_ne_zero
    have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hq i, Rat.cast_def, Nat.cast_mul, hcast]
    field_simp
    have he : (D : ℝ) = (q i).den * (m i : ℝ) := by exact_mod_cast hm i
    rw [he]
    ring

/-- Positive speeds have a common integral scale or a pair whose sum has irrational
ratio with every individual speed. -/
private theorem collision_period {k : ℕ} (v : Fin k → ℝ) (hv : ∀ i, 0 < v i) :
    (∃ c : ℝ, 0 < c ∧ ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ ∀ i, v i = c * w i) ∨
    ∃ a b : Fin k, a ≠ b ∧ ∀ i, Irrational (v i / (v a + v b)) := by
  classical
  rcases isEmpty_or_nonempty (Fin k) with hempty | hne
  · exact Or.inl ⟨1, one_pos, fun _ => 1, fun _ => one_pos, fun i => isEmptyElim i⟩
  let p := Classical.choice hne
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (hv p).ne'
  let s (i : Fin k) : ℝ := (f (v i) : ℝ) / v i
  have hs (i : Fin k) : s i * v i = (f (v i) : ℝ) := div_mul_cancel₀ _ (hv i).ne'
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ s ⟨p, Finset.mem_univ _⟩
  let higher := Finset.univ.filter (fun i => s a < s i)
  by_cases hh : higher.Nonempty
  · right
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image higher s hh
    have hab : s a < s b := (Finset.mem_filter.mp hb).2
    refine ⟨a, b, fun he => hab.ne (congrArg s he), ?_⟩
    let u := v a + v b
    have hu : 0 < u := add_pos (hv a) (hv b)
    let t : ℝ := (f u : ℝ) / u
    have ht : t * u = s a * v a + s b * v b := by
      rw [hs, hs, show t * u = _ from div_mul_cancel₀ _ hu.ne']
      simp [u]
    have hat : s a < t := by
      apply (mul_lt_mul_iff_left₀ hu).mp
      rw [ht]
      dsimp [u]
      linarith [mul_lt_mul_of_pos_right hab (hv b)]
    have htb : t < s b := by
      apply (mul_lt_mul_iff_left₀ hu).mp
      rw [ht]
      dsimp [u]
      linarith [mul_lt_mul_of_pos_right hab (hv a)]
    intro i
    rintro ⟨r, hr⟩
    have hvi : v i = (r : ℝ) * u := ((eq_div_iff hu.ne').mp hr).symm
    have hlin : f (v i) = r * f u := by
      have he : v i = r • u := by simpa only [Rat.smul_def] using hvi
      rw [he, map_smul, smul_eq_mul]
    have heq : s i = t := by
      apply (mul_left_inj' (hv i).ne').mp
      rw [hs, hlin, Rat.cast_mul, hvi, mul_left_comm t, show t * u = _ from div_mul_cancel₀ _ hu.ne']
    have himem : i ∈ higher := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hat⟩
    exact htb.not_ge (heq ▸ hmin i himem)
  · left
    have hc (i : Fin k) : s i = s a := by
      apply le_antisymm _ (ha i (Finset.mem_univ _))
      exact le_of_not_gt fun hi => hh ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    apply clear_denominators v hv (v p) (hv p) (fun i => f (v i))
    intro i
    have he := (hc i).trans (hc p).symm
    dsimp [s] at he
    rw [hf, Rat.cast_one] at he
    have hmul := (div_eq_div_iff (hv i).ne' (hv p).ne').mp he
    simpa using hmul.symm


/-- Rounding a time to its nearest integer costs at most half the absolute speed. -/
private theorem round_time_bound (s e : ℝ) :
    Gap (s * e) ≤ |e| / 2 + Gap ((round s : ℝ) * e) := by
  let x := (round s : ℝ) * e
  have h := (gap_ge_iff (s * e) _).mp le_rfl (round x)
  have htri : |s * e - round x| ≤ |s - round s| * |e| + |x - round x| := by
    rw [← abs_mul]
    convert abs_add_le ((s - round s) * e) (x - round x) using 2
    dsimp [x]
    ring
  have hr := mul_le_mul_of_nonneg_right (abs_sub_round s) (abs_nonneg e)
  change Gap (s * e) ≤ |e| / 2 + Gap x
  simp only [Gap, UnitAddCircle.norm_eq] at *
  linarith

/-- Remove one coordinate when its phase error is the negative of another. -/
private theorem error_witness {k : ℕ} (lower : RealRelative k) (e : Fin (k + 1) → ℝ)
    (hne : ∀ i, e i ≠ 0) {a b : Fin (k + 1)} (hab : a ≠ b) (hopp : e a = -e b) :
    ∃ s : ℝ, ∀ i, 1 / ((k : ℝ) + 1) ≤ Gap (s * e i) := by
  obtain ⟨s, hs⟩ := lower (fun i => |e (a.succAbove i)|) (fun i => abs_pos.mpr (hne _))
  have hrest (i : Fin (k + 1)) (hi : i ≠ a) : 1 / ((k : ℝ) + 1) ≤ Gap (s * e i) := by
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    simpa only [gap_mul_abs] using hs j
  refine ⟨s, fun i => ?_⟩
  by_cases hi : i = a
  · simpa [hi, hopp, Gap, mul_neg] using hrest b hab.symm
  · exact hrest i hi

/-- Normalized velocities with an irrational coordinate at every index and
a pair summing to one yield a strict witness from the preceding real case. -/
private theorem normalized_collision {k : ℕ} (lower : RealRelative k)
    (u : Fin (k + 1) → ℝ) (hu : ∀ i, Irrational (u i))
    {a b : Fin (k + 1)} (hab : a ≠ b) (hsum : u a + u b = 1) :
    ∃ t : ℝ, ∀ i, 1 / ((k : ℝ) + 2) < Gap (t * u i) := by
  let N := (k + 1) * (k + 2)
  have hN : 0 < N := by dsimp [N]; positivity
  have hNcast : (N : ℝ) = ((k : ℝ) + 1) * ((k : ℝ) + 2) := by simp [N]
  have hhalf : 1 / (N : ℝ) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    rw [hNcast]
    nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]
  obtain ⟨z, q, hq, _, hz⟩ := Real.exists_pi_nat_abs_mul_sub_lt u hN
  let e := fun i => (q : ℝ) * u i - z i
  have he (i) : |e i| < 1 / (N : ℝ) := hz i
  have hne i : e i ≠ 0 :=
    sub_ne_zero.mpr (((hu i).natCast_mul hq.ne').ne_int _)
  let l : ℤ := q - z a - z b
  have hl : (l : ℝ) = e a + e b := by
    dsimp [l, e]
    push_cast
    linear_combination -(q : ℝ) * hsum
  have hlbound : |(l : ℝ)| < 1 := by
    rw [hl]
    have := abs_add_le (e a) (e b)
    linarith [he a, he b]
  have hlz : |l| < (1 : ℤ) := by exact_mod_cast hlbound
  have hl0 : l = 0 := by rw [abs_lt] at hlz; omega
  have hopp : e a = -e b := by rw [hl0, Int.cast_zero] at hl; linarith
  obtain ⟨s, hs⟩ := error_witness lower e hne hab hopp
  have hmargin : 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 2) + 1 / (N : ℝ) := by
    rw [hNcast]
    field_simp
    ring
  refine ⟨(round s : ℝ) * q, fun i => ?_⟩
  have hrounded : 1 / ((k : ℝ) + 2) < Gap ((round s : ℝ) * e i) := by
    linarith [round_time_bound s (e i), hs i, he i, abs_nonneg (e i)]
  have hphase : ((round s : ℝ) * q) * u i =
      (round s : ℝ) * e i + ((round s * z i : ℤ) : ℝ) := by
    dsimp [e]
    push_cast
    ring
  rw [hphase]
  have hzero : (↑((round s * z i : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    apply (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr
    exact ⟨round s * z i, by simp [zsmul_eq_mul]⟩
  simpa only [Gap, AddCircle.coe_add, hzero, add_zero] using hrounded

/-- Integral cases through `k` suffice for every real tuple of length `k`. -/
private theorem realRelative_of_holds_up_to (k : ℕ) (h : ∀ j ≤ k, Holds j) : RealRelative k := by
  induction k with
  | zero => exact fun _ _ => ⟨0, fun i => i.elim0⟩
  | succ k ih =>
    intro v hv
    rcases collision_period v hv with ⟨c, hc, w, hw, hscale⟩ | ⟨a, b, hab, hu⟩
    · obtain ⟨s, hs⟩ := h _ le_rfl w hw
      refine ⟨s / c, fun i => ?_⟩
      simpa only [hscale, ← mul_assoc, div_mul_cancel₀ _ hc.ne'] using hs i
    · let p := v a + v b
      have hp : 0 < p := add_pos (hv a) (hv b)
      let u := fun i => v i / p
      have hsum : u a + u b = 1 := by
        change v a / p + v b / p = 1
        rw [← add_div, div_self hp.ne']
      obtain ⟨s, hs⟩ := normalized_collision (ih (fun j hj => h j (Nat.le_succ_of_le hj)))
        u hu hab hsum
      refine ⟨s / p, fun i => ?_⟩
      have ht : s / p * v i = s * u i := by dsimp [u]; ring
      rw [ht]
      convert (hs i).le using 1
      push_cast
      ring


private theorem holds_through_seven (k : ℕ) (hk : k ≤ 7) : Holds k := by
  interval_cases k
  · exact fun _ _ => ⟨0, fun i => i.elim0⟩
  · exact twoRunners
  · exact UnrestrictedBase.holds_of_list_bound (by decide)
      (Loneliness.SmallRunner.lonelyRunnerBound 2 (by decide))
  · exact UnrestrictedBase.holds_of_list_bound (by decide)
      (Loneliness.SmallRunner.lonelyRunnerBound 3 (by decide))
  · exact UnrestrictedBase.holds_four
  · exact UnrestrictedBase.holds_five
  · exact UnrestrictedBase.holds_six
  · exact holds_seven_iff_positive.mpr eight_unconditional

end RealReduction

/-- Each chosen observer among eight distinct real velocities has a time at
which every other runner is at least one eighth of a lap away. -/
theorem eight_real_speeds (s : Fin 8 → ℝ) (hs : Function.Injective s) (j : Fin 8) :
    ∃ t : ℝ, ∀ i : Fin 8, i ≠ j → 1 / 8 ≤ Gap (t * (s i - s j)) := by
  let v (a : Fin 7) := s (j.succAbove a) - s j
  have hv (a : Fin 7) : v a ≠ 0 := sub_ne_zero.mpr (hs.ne (j.succAbove_ne a))
  obtain ⟨t, ht⟩ := RealReduction.realRelative_of_holds_up_to 7 RealReduction.holds_through_seven
    (fun a => |v a|) (fun a => abs_pos.mpr (hv a))
  refine ⟨t, fun i hi => ?_⟩
  obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hi
  simpa only [RealReduction.gap_mul_abs, v, Nat.cast_ofNat, show (7 : ℝ) + 1 = 8 by norm_num]
    using ht a

#print axioms eight_real_speeds
end LonelyRunner
