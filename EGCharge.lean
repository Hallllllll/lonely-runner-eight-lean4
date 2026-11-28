module
public import GridSplit
import all GridSplit
@[expose] public noncomputable section
namespace LonelyRunner.EightGeometry
open GridSplit

/-- A period q/g is repeated g times. Speeds fixed by every shift have
zero cost when the given time already separates their coordinates. -/
def shiftCharge (b : Nat → Nat) (q x : Nat) : Nat :=
  let g := x.gcd q
  if g=q then 0 else g*b (q/g)

private theorem unit_count {q n x b : Nat} (hq : 0<q) (hn : 0<n)
    (cop : q.Coprime x) (wide : 2*q≤n*b) (t : ℝ) :
    (GridSplit.badShifts q n x t).card ≤ b := by
  let y : ℝ := -(q:ℝ)*t*x-q/n
  apply GridSplit.interval_bound hq hn cop t (⌊y⌋+1)
  intro z hz
  have span : 2*(q:ℝ)/n ≤ b := (div_le_iff₀ (by exact_mod_cast hn)).mpr
    (by exact_mod_cast (by simpa [mul_comm] using wide : 2*q≤b*n))
  have ends := abs_lt.mp hz
  have left : y < (z:ℝ) := by dsimp [y]; linarith
  have right : (z:ℝ) < y+b := by dsimp [y]; linarith [show (2:ℝ)*q/n=q/n+q/n by ring, ends.2]
  constructor
  · exact Int.add_one_le_iff.mpr (Int.floor_lt.mpr left)
  · have top := Int.lt_floor_add_one y
    exact_mod_cast (by push_cast; linarith : (z:ℝ)<((⌊y⌋+1+(b:ℤ):ℤ):ℝ))

private theorem periodic_gap (x : ℝ) (z : Nat) : Gap (x+(z:ℝ))=Gap x := by
  apply le_antisymm
  · apply (gap_ge_iff _ _).mpr
    intro m
    have h := (gap_ge_iff _ _).mp (le_refl (Gap (x+z))) (m+(z:ℤ))
    simpa only [Int.cast_add,Int.cast_natCast,add_sub_add_right_eq_sub] using h
  · apply (gap_ge_iff _ _).mpr
    intro m
    have h := (gap_ge_iff _ _).mp (le_refl (Gap x)) (m-(z:ℤ))
    convert h using 2 <;> push_cast <;> ring

private theorem cost {q n : Nat} (hq : 0<q) (hn : 0<n) (b : Nat→Nat)
    (wide : ∀ s, 0<s → s∣q → 2*s≤n*b s) (x : Nat) (t : ℝ)
    (safe : q∣x → 1/(n:ℝ)≤Gap (t*x)) : (GridSplit.badShifts q n x t).card≤shiftCharge b q x := by
  classical
  let g := x.gcd q
  let s := q/g
  let u := x/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right x hq
  have eqQ : s*g=q := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have eqX : u*g=x := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have sp : 0<s := Nat.pos_of_ne_zero (fun h => hq.ne' (eqQ.symm.trans (by rw [h,zero_mul])))
  have sd : s∣q := ⟨g,eqQ.symm⟩
  by_cases fixed : g=q
  · have dv : q∣x := Nat.gcd_eq_right_iff_dvd.mp fixed
    obtain ⟨u,hu⟩ := dv
    have empty : GridSplit.badShifts q n x t=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have h := (Finset.mem_filter.mp hj).2
      have eq : (t+(j.val:ℝ)/q)*x=t*x+(j.val*u:Nat) := by rw [hu]; push_cast; field_simp <;> ring
      rw [eq,periodic_gap] at h; exact h.not_ge (safe ⟨u,hu⟩)
    simp [empty]
  have cop : s.Coprime u := (Nat.coprime_div_gcd_div_gcd gp).symm
  let B := GridSplit.badShifts q n x t
  let R := GridSplit.badShifts s n u (t*g)
  have rem (j : B) : (⟨j.val.val%s,Nat.mod_lt _ sp⟩ : Fin s)∈R := by
    have orig := (Finset.mem_filter.mp j.property).2
    have jm := Nat.mod_add_div j.val.val s
    have jr : (j.val.val:ℝ)=(j.val.val%s:Nat)+(s:ℝ)*(j.val.val/s:Nat) := by exact_mod_cast jm.symm
    have Q : (q:ℝ)=(s:ℝ)*g := by exact_mod_cast eqQ.symm
    have X : (x:ℝ)=(u:ℝ)*g := by exact_mod_cast eqX.symm
    have eq : (t+(j.val.val:ℝ)/q)*x=(t*g+(j.val.val%s:Nat)/(s:ℝ))*u+((j.val.val/s)*u:Nat) := by
      rw [jr,Q,X]; push_cast; field_simp; ring
    rw [eq,periodic_gap] at orig
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,orig⟩
  let f (j : B) : R × Fin g := (⟨_,rem j⟩,⟨j.val.val/s,(Nat.div_lt_iff_lt_mul sp).mpr
    (by rw [mul_comm,eqQ]; exact j.val.isLt)⟩)
  have inj : Function.Injective f := by
    intro a c h
    have hr : a.val.val%s=c.val.val%s := congrArg (fun z : R × Fin g => z.1.val.val) h
    have hd : a.val.val/s=c.val.val/s := congrArg (fun z : R × Fin g => z.2.val) h
    apply Subtype.ext; apply Fin.ext
    have ha := Nat.mod_add_div a.val.val s
    have hc := Nat.mod_add_div c.val.val s
    rw [hr,hd,hc] at ha; exact ha.symm
  have bound : B.card ≤ R.card*g := by simpa using Fintype.card_le_of_injective f inj
  change B.card ≤ if g=q then 0 else g*b s
  rw [if_neg fixed,mul_comm g]
  exact bound.trans (Nat.mul_le_mul_right g (unit_count sp hn cop (wide s sp sd) (t*g)))

theorem cyclic_repair {ι : Type*} [Fintype ι] {q n : Nat}
    (hq : 0<q) (hn : 0<n) (b : Nat→Nat)
    (wide : ∀ s,0<s → s∣q → 2*s≤n*b s) (v : ι→Nat) (t : ℝ)
    (safe : ∀ i,q∣v i → 1/(n:ℝ)≤Gap (t*v i))
    (budget : ∑ i,shiftCharge b q (v i)<q) :
    ∃ j : Fin q,∀ i,1/(n:ℝ)≤Gap ((t+(j.val:ℝ)/q)*v i) := by
  classical
  let U := Finset.univ.biUnion (fun i => GridSplit.badShifts q n (v i) t)
  have le : U.card≤∑ i,shiftCharge b q (v i) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => cost hq hn b wide _ _ (safe i)))
  obtain ⟨j,hj⟩ := GridSplit.missed U (le.trans_lt budget)
  refine ⟨j,fun i => ?_⟩
  by_contra! no
  exact hj (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩⟩)

#print axioms cyclic_repair
end LonelyRunner.EightGeometry
