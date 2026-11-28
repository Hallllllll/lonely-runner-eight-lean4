import EGCutoff
import Seven31
namespace LonelyRunner.EightGeometry
open Staircase Seven
abbrev Fails (v : I → Nat) := ¬ ∃ t : ℝ,∀ i,1/8≤Gap (t*v i)

theorem product_bound (v : I → Nat) (hv : ∀ i,0<v i) (prim : Primitive v) (bad : Fails v) :
    (7:Nat)^7 * (∏ i,v i) ≤ 33554432^7 := by
  have gm := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin 7 => (1:ℝ))
    (fun i => (v i : ℝ)) (by simp) (by norm_num) (by intros; positivity)
  simp at gm
  have power := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg (by intros; positivity)) _) gm 7
  have cancel := Real.rpow_inv_natCast_pow (x := ∏ i, (v i : ℝ)) (n := 7) (by positivity) (by decide)
  norm_num only [Nat.cast_ofNat] at cancel
  simp only [one_div] at cancel
  rw [cancel,div_pow] at power
  have hnum := (le_div_iff₀ (by positivity)).mp power
  rw [mul_comm] at hnum
  have amgm : 7^7 * (∏ i,v i) ≤ (∑ i,v i)^7 := by exact_mod_cast hnum
  exact amgm.trans (Nat.pow_le_pow_left (sum_bound v hv prim bad) _)

private theorem small (v : I → Nat) (bad : Fails v) {d : Nat} (hd : 0<d) (hle : d≤8) :
    d ∣ ∏ i,v i := by
  by_contra none
  apply bad
  refine ⟨1/(d:ℝ),fun i => ?_⟩
  have nd : ¬d∣v i := fun hi => none (hi.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i)))
  have r := Nat.mod_lt (v i) hd
  have nz : v i%d ≠ 0 := fun h => nd (Nat.dvd_of_mod_eq_zero h)
  have w := residue_iff 8 1 d (v i) (by decide) hd
  push_cast at w
  apply w.mpr; simp only [one_mul]; omega

theorem lcmDvd {l : List Nat} {N} (h : ∀ d∈l,d∣N) : l.foldr Nat.lcm 1 ∣ N := by
  induction l with
  | nil => exact one_dvd _
  | cons p ps ih => exact Nat.lcm_dvd (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem forced {v : I → Nat} (bad : Fails v) : 840 ∣ ∏ i,v i := by
  have eq : [3,5,7,8].foldr Nat.lcm 1=840 := by decide
  rw [←eq]; apply lcmDvd; intro d h
  simp at h; rcases h with rfl|rfl|rfl|rfl <;> exact small _ bad (by decide) (by decide)

theorem useGrid {p} (pos : 0<p) (v : I → Nat) (miss : ∀ i, ¬ p∣v i)
    (odd : ∃ j k, j≠k ∧ ¬2∣v j ∧ ¬2∣v k) (eight : ∃ i,8∣v i) (g : GridCloses p) :
    ∃ t : ℝ,∀ i,1/8≤Gap (t*v i) := by
  let w (i : Fin 7) : Fin (8*p) := ⟨v i%(8*p),Nat.mod_lt _ (by omega)⟩
  have div (d : ℕ) (hd : d ∣ 8*p) (i : Fin 7) : d ∣ (w i).val ↔ d ∣ v i := by
    simp only [w,Nat.dvd_iff_mod_eq_zero,Nat.mod_mod_of_dvd _ hd]
  obtain ⟨j,k,ne,hj,hk⟩ := odd
  obtain ⟨l,hl⟩ := eight
  have even : 2 ∣ 8*p := dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _
  obtain ⟨a,ha⟩ := g w (fun i h => miss i ((div p (dvd_mul_left p 8) i).mp h))
    ⟨j,k,ne,fun h => hj ((div 2 even j).mp h),fun h => hk ((div 2 even k).mp h)⟩
    ⟨l,(div 8 (dvd_mul_right 8 p) l).mpr hl⟩
  refine ⟨a.val/(8*p:Nat),fun i => ?_⟩
  apply (residue_iff 8 a.val (8*p) (v i) (by decide) (by omega)).mpr
  have h := ha i
  simp only [Good,w,Nat.mul_mod_mod] at h
  omega

/-- Any extra divisor is combined using lcm, without a coprimality assumption. -/
theorem of_mass (D : Nat) (ps : List Nat) (pos : ∀ p∈ps,0<p)
    (extra : ∀ v : I→Nat, (∀ i,0<v i) → Primitive v → Function.Injective v → Fails v → D∣∏ i,v i)
    (mass : 33554432^7 < 7^7 * (840::D::ps).foldr Nat.lcm 1)
    (grids : ∀ p∈ps,GridCloses p) : Holds 7 := by
  by_contra fail
  obtain ⟨v,hv,prim,inj,_,bad,odd,eight,_⟩ := seven_obstruction fail
  have div : (840::D::ps).foldr Nat.lcm 1 ∣ ∏ i,v i := by
    apply lcmDvd
    intro q h; rcases List.mem_cons.mp h with rfl|h
    · exact forced bad
    rcases List.mem_cons.mp h with rfl|h
    · exact extra _ hv prim inj bad
    by_contra nd
    apply bad
    exact useGrid (pos _ h) _ (fun i dv => nd (dv.trans (Finset.dvd_prod_of_mem v (Finset.mem_univ i))))
      odd eight (grids _ h)
  exact mass.not_ge ((Nat.mul_le_mul_left _ (Nat.le_of_dvd (Finset.prod_pos (fun i _ => hv i)) div)).trans (product_bound v hv prim bad))

theorem of_first24 (g : ∀ p∈primes.take 24,GridCloses p) : Holds 7 :=
  of_mass 1 _ (by decide) (fun _ _ _ _ _ => one_dvd _) (by decide) g

theorem of_first21 (smallPrimes : ∀ v : I→Nat, (∀ i,0<v i) → Primitive v → Function.Injective v →
    Fails v → 355511 ∣ ∏ i,v i) (g : ∀ p∈primes.take 21,GridCloses p) : Holds 7 :=
  of_mass 355511 _ (by decide) smallPrimes (by decide) g

#print axioms product_bound
#print axioms of_first24
#print axioms of_first21
end LonelyRunner.EightGeometry
