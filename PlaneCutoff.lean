module

public import Staircase
public import LonelyRunner.FiberReduction

@[expose] public noncomputable section
namespace LonelyRunner.Staircase

/-- Merge two coordinates in the integer plane spanned by v and z. Taking adjacent
distinct slopes puts their weighted mean in a gap of the entire slope set. -/
private theorem merge {n : ℕ} (v : Fin (n+1) → ℕ) (hv : ∀ i, 0 < v i)
    (z : Fin (n+1) → ℤ) (ind : ¬ ∃ b : ℝ, ∀ i, b * v i = (z i : ℝ)) :
    ∃ A B : ℤ, ∃ i j : Fin (n+1), i ≠ j ∧
      (∀ k, B * z k - A * v k ≠ 0) ∧
      B * z i - A * v i = -(B * z j - A * v j) := by
  classical
  let slope (k : Fin (n+1)) := (z k : ℝ) / v k
  have pos k : (0:ℝ) < v k := by exact_mod_cast hv k
  have val k : slope k * v k = z k := div_mul_cancel₀ _ (pos k).ne'
  obtain ⟨i, _, first⟩ := Finset.exists_min_image Finset.univ slope Finset.univ_nonempty
  let upper := Finset.univ.filter (fun k => slope i < slope k)
  have nonempty : upper.Nonempty := by
    by_contra hempty
    apply ind
    refine ⟨slope i, fun k => ?_⟩
    have hle := first k (Finset.mem_univ _)
    have he : slope i = slope k := by
      apply le_antisymm hle
      by_contra! h
      exact hempty ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [he, val]
  obtain ⟨j, hj, second⟩ := Finset.exists_min_image upper slope nonempty
  have hij := (Finset.mem_filter.mp hj).2
  let A := z i + z j
  let B : ℤ := (v i : ℤ) + v j
  have bp : (0 : ℝ) < (B : ℝ) := by dsimp [B]; push_cast; exact add_pos (pos i) (pos j)
  let mean := (A : ℝ) / B
  have left : slope i < mean := by
    apply (lt_div_iff₀ bp).mpr
    have h := mul_lt_mul_of_pos_right hij (pos j)
    dsimp [A, B]
    push_cast
    rw [mul_add, val]
    linarith [val j]
  have right : mean < slope j := by
    apply (div_lt_iff₀ bp).mpr
    have h := mul_lt_mul_of_pos_right hij (pos i)
    dsimp [A, B]
    push_cast
    rw [mul_add, val j]
    linarith [val i, val j]
  refine ⟨A, B, i, j, fun he => (ne_of_lt hij) (congrArg slope he), fun k hz => ?_, ?_⟩
  · have hr : (B : ℝ) * z k - (A : ℝ) * v k = 0 := by exact_mod_cast hz
    have he : slope k = mean := by
      apply (div_eq_div_iff (pos k).ne' bp.ne').mpr
      linarith
    have mem : k ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [he]; exact left⟩
    exact right.not_ge (by simpa only [he] using second k mem)
  · dsimp [A, B]
    ring

/-- Round a coefficient in this plane. The loss is half the coordinate error of
the short direction. The construction requires only the immediately lower case. -/
private theorem liftPlane {n : ℕ} (lower : Holds n) (v : Fin (n+1) → ℕ)
    (hv : ∀ i, 0 < v i) (z : Fin (n+1) → ℤ)
    (ind : ¬ ∃ b : ℝ, ∀ i, b * v i = (z i : ℝ))
    (c ε : ℝ) (approx : ∀ i, |(z i : ℝ) - c*v i| ≤ ε) :
    ∃ T : ℝ, ∀ i, 1 / ((n:ℝ)+1) - ε/2 ≤ Gap (T*v i) := by
  obtain ⟨A, B, i, j, hij, nz, pair⟩ := merge v hv z ind
  let w (k : Fin (n+1)) : ℤ := B*z k - A*v k
  obtain ⟨t, ht⟩ := lower (fun k => (w (j.succAbove k)).natAbs)
    (fun k => Int.natAbs_pos.mpr (nz _))
  have signed (k : Fin (n+1)) (hk : k ≠ j) : 1 / ((n:ℝ)+1) ≤ Gap (t*w k) := by
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
    have h := ht a
    rw [Nat.cast_natAbs, Int.cast_abs] at h
    rcases le_total 0 (w (j.succAbove a) : ℝ) with hpos | hneg
    · simpa [abs_of_nonneg hpos] using h
    · simpa [abs_of_nonpos hneg, Gap] using h
  have all (k : Fin (n+1)) : 1 / ((n:ℝ)+1) ≤ Gap (t*w k) := by
    by_cases he : k = j
    · subst k
      have hpair : w i = -w j := pair
      have h := signed i hij
      simpa [hpair, Gap] using h
    · exact signed k he
  let m := round (t*B)
  let e := t*B - (m:ℝ)
  let T := e*c - t*A
  have er : |e| ≤ 1/2 := abs_sub_round _
  refine ⟨T, fun k => (gap_ge_iff _ _).mpr fun l => ?_⟩
  have sep := (gap_ge_iff _ _).mp (all k) (l + m*z k)
  have identity : t*w k - ((l+m*z k : ℤ):ℝ) =
      (T*v k - l) + e*((z k:ℝ) - c*v k) := by
    dsimp [T, e, w]
    push_cast
    ring
  rw [identity] at sep
  have herr := mul_le_mul er (approx k) (abs_nonneg _) (by norm_num)
  have tri := abs_add_le (T*v k - l) (e*((z k:ℝ)-c*v k))
  rw [abs_mul] at tri
  linarith

theorem sumCutoff {n Q : ℕ} (lower : Holds n) (v : Fin (n+1) → ℕ)
    (hv : ∀ i, 0 < v i) (prim : Primitive v) (hQ : 0 < Q)
    (margin : 1 / ((n:ℝ)+2) ≤ 1 / ((n:ℝ)+1) - (1/(Q:ℝ))/2)
    (bad : ¬ ∃ t : ℝ, ∀ i, 1 / ((n:ℝ)+2) ≤ Gap (t*v i)) :
    ∑ i, v i ≤ Q ^ n := by
  by_contra! large
  have boxes : Q ^ (n+1) < Q * ∑ i, v i := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left large hQ
  obtain ⟨z, ind, c, approx⟩ := shortDirection v hv prim hQ boxes
  obtain ⟨t, ht⟩ := liftPlane lower v hv z ind c _ approx
  exact bad ⟨t, fun i => margin.trans (ht i)⟩

/-- Eliminate the geometric hypothesis from the archive assembly. -/
theorem fourteen_of_base_and_fibers (lower : Holds 12)
    (cert : ∀ p ∈ archiveGates, ClosesFiber14 p) : FourteenRunners := by
  refine fourteen_of_certified_fibers lower ?_ cert
  intro v hv _ prim bad
  exact sumCutoff (Q := 91) lower v hv prim (by decide) (by norm_num) (by convert bad using 1; norm_num)

end LonelyRunner.Staircase
