import EGLine
import EGRound
import EGTriple
import BaseFive
import SixBase
namespace LonelyRunner.EightGeometry
open Staircase UnrestrictedBase

/-- A triple collision sharpens the one-direction staircase cutoff for seven speeds. -/
theorem sum_bound (v : I → Nat) (hv : ∀ i,0<v i) (prim : Primitive v)
    (bad : ¬∃ T : ℝ,∀ i,1/8 ≤ Gap (T*v i)) : ∑ i,v i ≤ 33554432 := by
  by_contra! large
  obtain ⟨z,w,c,d,iz,iw,izw,near⟩ := triple v hv prim large
  by_cases ind : Independent v z w
  · obtain ⟨A,B,C,h⟩ := three_space holds_five v hv z w iz ind
    obtain ⟨m,n,rounding⟩ := triangleRound B C
    let T := A+(B-m)*c+(C-n)*d
    apply bad
    refine ⟨T,fun i => (gap_ge_iff _ _).mpr (fun l => ?_)⟩
    let u := (z i:ℝ)-c*v i
    let s := (w i:ℝ)-d*v i
    have N := near i
    have p : |16*u|≤1 := by rw [abs_mul]; norm_num; linarith [N.1]
    have q : |16*s|≤1 := by rw [abs_mul]; norm_num; linarith [N.2.1]
    have r : |16*u-16*s|≤1 := by rw [←mul_sub,abs_mul]; norm_num; linarith [N.2.2]
    have rr := rounding (16*u) (16*s) p q r
    rw [show (B-m)*(16*u)+(C-n)*(16*s)=16*((B-m)*u+(C-n)*s) by ring,abs_mul] at rr
    rw [abs_of_nonneg (by norm_num : (0:ℝ)≤16)] at rr
    have far := (gap_ge_iff _ _).mp (h i) (l+m*z i+n*w i)
    have eq : (A*v i+B*z i+C*w i)-((l+m*z i+n*w i:ℤ):ℝ) =
        (T*v i-l)+((B-m)*u+(C-n)*s) := by dsimp [T,u,s]; push_cast; ring
    rw [eq] at far
    linarith [abs_add_le (T*v i-l) ((B-m)*u+(C-n)*s)]
  · exact bad (collinear v hv holds_six z w c d iz iw izw near ind)

#print axioms sum_bound
end LonelyRunner.EightGeometry
