import PlaneCutoff
import SixBase

namespace LonelyRunner.Seven
open Staircase UnrestrictedBase

def primes : List ℕ :=
  [31,37,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,
    139,149,151,157,163]

def Good (p a v : ℕ) : Prop :=
  p ≤ a*v % (8*p) ∧ a*v % (8*p) ≤ 7*p

private theorem small_factor (v : Fin 7 → ℕ)
    (bad : ¬ ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i)) (d : ℕ) (hd : 0 < d) (hle : d ≤ 8) :
    ∃ i, d ∣ v i := by
  by_contra! miss
  apply bad
  refine ⟨1/(d:ℝ), fun i => ?_⟩
  have r := Nat.mod_lt (v i) hd
  have nz : v i % d ≠ 0 := fun h => miss i (Nat.dvd_of_mod_eq_zero h)
  have w := residue_iff 8 1 d (v i) (by decide) hd
  push_cast at w
  apply w.mpr
  simp only [one_mul]
  omega

private theorem baseMass (v : Fin 7 → ℕ) (hv : ∀ i, 0 < v i)
    (bad : ¬ ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i))
    (hs : ∑ i, v i ≤ 28^6) : ∃ p ∈ primes, ∀ i, ¬p ∣ v i := by
  classical
  have lcmDvd (ps : List ℕ) {N : ℕ} (h : ∀ p ∈ ps, p ∣ N) :
      ps.foldr Nat.lcm 1 ∣ N := by
    induction ps with
    | nil => exact one_dvd _
    | cons p ps ih => exact Nat.lcm_dvd (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
  by_contra! hall
  have allDiv (d : ℕ) (hd : 0 < d) (h : d ≤ 8) : d ∣ ∏ i, v i := by
    obtain ⟨i,hi⟩ := small_factor v bad d hd h
    exact hi.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i))
  have bound := Nat.le_of_dvd (Finset.prod_pos (fun i _ => hv i))
    (lcmDvd ([3,5,7,8] ++ primes) fun p hp => by
      rcases List.mem_append.mp hp with small | hp
      · simp at small
        rcases small with rfl | rfl | rfl | rfl <;> exact allDiv _ (by decide) (by decide)
      obtain ⟨i,hi⟩ := hall p hp
      exact hi.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  have gm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 7 => (1:ℝ))
    (fun i => (v i : ℝ)) (by simp) (by norm_num) (by intros; positivity)
  simp at gm
  have power := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intros; positivity)) _) gm 7
  have cancel := Real.rpow_inv_natCast_pow (x := ∏ i, (v i : ℝ)) (n := 7) (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at cancel
  simp only [one_div] at cancel
  rw [cancel, div_pow] at power
  have hnum := (le_div_iff₀ (by positivity)).mp power
  rw [mul_comm] at hnum
  have amgm : 7^7 * (∏ i, v i) ≤ (∑ i, v i)^7 := by exact_mod_cast hnum
  have le := (Nat.mul_le_mul_left (7^7) bound).trans (amgm.trans (Nat.pow_le_pow_left hs 7))
  have gt : (28^6)^7 < 7^7 * ([3,5,7,8] ++ primes).foldr Nat.lcm 1 := by
    set_option maxRecDepth 16384 in decide
  exact gt.not_ge le

/-- A real failure forces simultaneous failure at every numerator of a missing Rosenfeld prime. -/
theorem seven_obstruction (fail : ¬ Holds 7) :
    ∃ v : Fin 7 → ℕ, (∀ i, 0 < v i) ∧ Primitive v ∧ Function.Injective v ∧
      (∑ i, v i ≤ 28^6) ∧ (¬ ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i)) ∧
      (∃ j k, j ≠ k ∧ ¬2 ∣ v j ∧ ¬2 ∣ v k) ∧ (∃ i, 8 ∣ v i) ∧
      ∃ p ∈ primes, (∀ i, ¬p ∣ v i) ∧ ∀ a : Fin (8*p), ∃ i, ¬Good p a.val (v i) := by
  classical
  let E (a : ℕ) := ∃ v : Fin 7 → ℕ, v 0 = a ∧ (∀ i, 0 < v i) ∧
    ¬ ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i)
  have existence : ∃ a, E a := by
    by_contra none
    apply fail
    intro v hv
    norm_num
    by_contra bad
    exact none ⟨v 0, v, rfl, hv, bad⟩
  obtain ⟨v, h0, hv, bad⟩ := Nat.find_spec existence
  have prim : Primitive v := by
    intro q hq
    by_contra! big
    let u i := v i / q
    have eqv i : u i * q = v i := Nat.div_mul_cancel (hq i)
    have hu i : 0 < u i := Nat.div_pos (Nat.le_of_dvd (hv i) (hq i)) (by omega)
    apply Nat.find_min existence (m := u 0) (h0 ▸ Nat.div_lt_self (hv 0) big)
    refine ⟨u, rfl, hu, ?_⟩
    rintro ⟨t,ht⟩
    apply bad
    refine ⟨t/q, fun i => ?_⟩
    have eq : t/q*v i = t*u i := by rw [← eqv i, Nat.cast_mul]; field_simp
    simpa only [eq] using ht i
  have inj : Function.Injective v := by
    intro i j he
    by_contra hij
    obtain ⟨t, ht⟩ := holds_six (fun k => v (j.succAbove k)) (fun k => hv _)
    have hs k (hk : k ≠ j) : 1/8 ≤ Gap (t*v k) := by
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      exact (by norm_num : (1:ℝ)/8 ≤ 1/((6:ℝ)+1)).trans (ht l)
    apply bad
    refine ⟨t, fun k => ?_⟩
    by_cases e : k = j
    · simpa only [e, he] using hs i hij
    · exact hs k e
  have bound := sumCutoff (Q := 28) holds_six v hv prim (by decide) (by norm_num)
    (by convert bad using 1; norm_num)
  obtain ⟨p,mem,miss⟩ := baseMass v hv bad bound
  have odd₁ : ∃ j, ¬2 ∣ v j := by
    by_contra! hd
    have := prim 2 hd
    omega
  obtain ⟨j,hj⟩ := odd₁
  have odd₂ : ∃ k, j ≠ k ∧ ¬2 ∣ v k := by
    by_contra! none
    obtain ⟨t,ht⟩ := holds_six (fun k => v (j.succAbove k)) (fun _ => hv _)
    have near (i : Fin 7) (hi : i ≠ j) : 1/(8:ℝ) ≤ Gap (t*v i) := by
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hi
      exact (by norm_num : (1:ℝ)/8 ≤ 1/((6:ℝ)+1)).trans (ht l)
    obtain ⟨s,_,hs⟩ := repair_one_exception (n:=8) v j (by decide) (by decide)
      hj (fun i hi => none i (Ne.symm hi)) t near
    exact bad ⟨s,hs⟩
  obtain ⟨k,hk,ho⟩ := odd₂
  refine ⟨v,hv,prim,inj,bound,bad,⟨j,k,hk,hj,ho⟩,small_factor v bad 8 (by decide) (by decide),
    p,mem,miss,?_⟩
  intro a
  by_contra! ok
  have pos : ∀ q ∈ primes, 0 < q := by decide
  apply bad
  refine ⟨(a.val:ℝ)/(8*p:ℕ), fun i => ?_⟩
  have iff := residue_iff 8 a.val (8*p) (v i) (by decide) (Nat.mul_pos (by decide) (pos p mem))
  apply iff.mpr
  have ⟨lo,hi⟩ := ok i
  omega

#print axioms seven_obstruction
end LonelyRunner.Seven
