import EGPrimes
namespace LonelyRunner.EightGeometry
open Staircase Seven

/-- Speeds in a factor-seven interval have the explicit witness 1/(8 min). -/
theorem spread (v : I→Nat) (hv : ∀ i,0<v i) (bad : Fails v) : ∃ a b,7*v a<v b := by
  obtain ⟨a,_,minv⟩ := Finset.exists_min_image Finset.univ v Finset.univ_nonempty
  by_contra! bound
  apply bad
  refine ⟨1/(8*v a:Nat),fun i => ?_⟩
  have va := hv a
  have lo := minv i (Finset.mem_univ _)
  have hi := bound a i
  have h := residue_iff 8 1 (8*v a) (v i) (by decide) (by omega)
  push_cast at h ⊢
  apply h.mpr
  simp only [one_mul,Nat.mod_eq_of_lt (show v i<8*v a by omega)]
  omega

private def weight (a b i : I) := if i=a then 28 else if i=b then 4 else 7
private theorem constants : ∀ a b : I,a≠b → ∏ i,weight a b i=16*7^6 := by decide +kernel

/-- Penalized AM–GM on the original integer product. -/
theorem spread_product (v : I→Nat) (hv : ∀ i,0<v i) (prim : Primitive v) (bad : Fails v) :
    (16*7^6) * (∏ i,v i) ≤ 33554432^7 := by
  obtain ⟨a,b,far⟩ := spread v hv bad
  have ne : a≠b := by rintro rfl; omega
  let w (i : I) := weight a b i*v i
  have eq (i : I) : w i+(if i=b then 3*v b else 0) = 7*v i+(if i=a then 21*v a else 0) := by
    dsimp [w,weight]; split_ifs <;> subst_vars <;> omega
  have sum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => eq i)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum] at sum
  have upper : ∑ i,w i ≤ 7*33554432 := by have := sum_bound v hv prim bad; omega
  have gm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 7 => (1:ℝ))
    (fun i => (w i : ℝ)) (by simp) (by norm_num) (by intros; positivity)
  simp at gm
  have power := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intros; positivity)) _) gm 7
  have cancel := Real.rpow_inv_natCast_pow (x := ∏ i, (w i : ℝ)) (n := 7) (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at cancel
  simp only [one_div] at cancel
  rw [cancel,div_pow] at power
  have hnum := (le_div_iff₀ (by positivity)).mp power
  rw [mul_comm] at hnum
  have amgm : 7^7 * (∏ i,w i) ≤ (∑ i,w i)^7 := by exact_mod_cast hnum
  have le := amgm.trans (Nat.pow_le_pow_left upper 7)
  simp only [w,Finset.prod_mul_distrib,constants a b ne] at le
  omega
#print axioms spread_product
end LonelyRunner.EightGeometry
