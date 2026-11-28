module
public import Staircase
import all Staircase
import Mathlib.Combinatorics.Pigeonhole

@[expose] public noncomputable section
namespace LonelyRunner.EightGeometry
open Staircase

/-- Three staircase vertices in one box have coherent real offsets and
three pairwise nonparallel differences (relative to the speed line). -/
theorem triple (v : Fin 7 → Nat) (hv : ∀ i,0<v i) (prim : Primitive v)
    (large : 2*16^6 < ∑ i,v i) :
    ∃ (z w : Fin 7 → ℤ) (c d : ℝ),
    (¬∃ b : ℝ, ∀ i, b*v i=(z i:ℝ)) ∧
    (¬∃ b : ℝ, ∀ i, b*v i=(w i:ℝ)) ∧
    (¬∃ b : ℝ, ∀ i, b*v i=((w i-z i:ℤ):ℝ)) ∧
    ∀ i, |(z i:ℝ)-c*v i|≤1/16 ∧ |(w i:ℝ)-d*v i|≤1/16 ∧
      |((z i:ℝ)-c*v i)-((w i:ℝ)-d*v i)|≤1/16 := by
  classical
  choose x t hx ht using Staircase.vertex v hv
  let S := ∑ i,v i
  let box (k : Fin (16*S)) (i : Fin 7) : Fin 16 := ⟨x k.val i %16,Nat.mod_lt _ (by decide)⟩
  have big : (Finset.univ : Finset (Fin 7 → Fin 16)).card*2 <
      (Finset.univ : Finset (Fin (16*S))).card := by simp [S]; omega
  obtain ⟨y,_,many⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=box) (fun i _ => Finset.mem_univ _) big
  obtain ⟨T,sub,num⟩ := Finset.exists_subset_card_eq (show 3≤_ from many)
  let eqv : Fin 3 ≃ T := Fintype.equivOfCardEq (by simp [num])
  let k (j : Fin 3) := (eqv j).val
  have ki : Function.Injective k := fun _ _ e => eqv.injective (Subtype.ext e)
  have bybox (j : Fin 3) : box (k j)=y := (Finset.mem_filter.mp (sub (eqv j).property)).2
  let P (j : Fin 3) (i : Fin 7) : ℤ := (x (k j).val i /16 : Nat)
  let D (a b : Fin 3) (i : Fin 7) := P a i-P b i
  let c (a b : Fin 3) := (t (k a).val-t (k b).val)/16
  have diff (a b : Fin 3) (i : Fin 7) :
      (x (k a).val i : ℤ)-x (k b).val i=16*D a b i := by
    have he : x (k a).val i%16=x (k b).val i%16 := congrArg Fin.val (congrFun ((bybox a).trans (bybox b).symm) i)
    dsimp [D,P]; omega
  have nonpar {a b : Fin 3} (ne : a≠b) : ¬∃ r : ℝ, ∀ i,r*v i=(D a b i:ℝ) := by
    rintro ⟨r,hr⟩; obtain ⟨m,rfl⟩ := Staircase.integerScale v hv prim _ r hr
    have coord i : (x (k a).val i:ℤ)-x (k b).val i=(16*m)*v i := by
      have h : m*(v i:ℤ)=D a b i := by exact_mod_cast hr i
      rw [diff,←h,mul_assoc]
    have total := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => coord i)
    rw [Finset.sum_sub_distrib,←Finset.mul_sum] at total
    have hz : ((k a).val:ℤ)-(k b).val=(16*m)*S := by simpa only [←Nat.cast_sum,hx,S] using total
    have ka := (k a).isLt
    have kb := (k b).isLt
    by_cases hm : m=0
    · subst m; exact ne (ki (Fin.ext (by omega)))
    have nz : 0<(S:ℤ) := by
      have ns : 0<S := by dsimp [S]; omega
      exact_mod_cast ns
    rcases lt_or_gt_of_ne hm with h|h
    · have hh := mul_le_mul_of_nonneg_right (show 16*m ≤ -16 by omega) nz.le; omega
    · have hh := mul_le_mul_of_nonneg_right (show 16≤16*m by omega) nz.le; omega
  have near (a b : Fin 3) i : |(D a b i:ℝ)-c a b*v i|≤1/16 := by
    have hd : (x (k a).val i:ℝ)-x (k b).val i=16*D a b i := by exact_mod_cast diff a b i
    dsimp [c]; rw [abs_le]
    constructor <;> linarith [(ht (k a).val i).1,(ht (k b).val i).1,(ht (k a).val i).2,(ht (k b).val i).2]
  refine ⟨D 1 0,D 2 0,c 1 0,c 2 0,nonpar (by decide),nonpar (by decide),?_,fun i => ⟨near _ _ _,near _ _ _,?_⟩⟩
  · convert nonpar (a:=2) (b:=1) (by decide) using 5 <;> dsimp [D] <;> ring
  · convert near 1 2 i using 2 <;> dsimp [D,c] <;> push_cast <;> ring
end LonelyRunner.EightGeometry
