module
public import PlaneCutoff
import all PlaneCutoff
@[expose] public noncomputable section
namespace LonelyRunner.EightGeometry
open Staircase

/-- A rational plane through a positive direction admits a common time in its two parameters. -/
private theorem plane {n : ℕ} (lower : Holds n) (v : Fin (n+1) → ℕ)
    (pos : ∀ i, 0<v i) (z : Fin (n+1) → ℤ)
    (ind : ¬ ∃ b : ℝ, ∀ i, b*v i=(z i:ℝ)) :
    ∃ a b : ℝ, ∀ i, 1/((n:ℝ)+1) ≤ Gap (a*v i+b*z i) := by
  obtain ⟨A,B,i,j,ne,nz,pair⟩ := Staircase.merge v pos z ind
  let w (k : Fin (n+1)) := B*z k-A*v k
  obtain ⟨t,ht⟩ := lower (fun k => (w (j.succAbove k)).natAbs) (fun k => Int.natAbs_pos.mpr (nz _))
  have hit (k : Fin (n+1)) (hk : k≠j) : 1/((n:ℝ)+1) ≤ Gap (t*w k) := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    have h := ht l
    rw [Nat.cast_natAbs,Int.cast_abs] at h
    rcases le_total 0 (w (j.succAbove l):ℝ) with p|m
    · simpa [abs_of_nonneg p] using h
    · simpa [abs_of_nonpos m,Gap] using h
  refine ⟨-t*A,t*B,fun k => ?_⟩
  have h : 1/((n:ℝ)+1) ≤ Gap (t*w k) := by
    by_cases e : k=j
    · subst k; have eq : w i= -w j := pair; simpa [eq,Gap] using hit i ne
    · exact hit k e
  convert h using 2; simp [w]; ring

abbrev I := Fin 7
def Independent (v : I → Nat) (z w : I → Int) :=
  ¬ ∃ a b : ℝ, ∀ i, (w i:ℝ)=a*v i+b*z i

/-- The first merge produces an integer plane with an opposite pair. After
deleting that coordinate and orienting signs, the second merge uses Holds 5. -/
theorem three_space (lower : Holds 5) (v : I → Nat) (pos : ∀ i, 0<v i) (z w : I → Int)
    (iz : ¬ ∃ a : ℝ, ∀ i, a*v i=(z i:ℝ)) (iw : Independent v z w) :
    ∃ a b c : ℝ, ∀ i, 1/6 ≤ Gap (a*v i+b*z i+c*w i) := by
  obtain ⟨A,B,i,j,ne,nz,pair⟩ := Staircase.merge v pos z iz
  -- Use positive B = v i + v j explicitly; merge's exported existential
  -- need only supply the nonvanishing coordinate and opposite pair.
  let D : ℤ := v i+v j
  let E : ℤ := w i+w j
  let Z (k : I) := B*z k-A*v k
  let W (k : I) := D*w k-E*v k
  have dpos : (D:ℝ)≠0 := by have := pos i; dsimp [D]; exact_mod_cast (show v i+v j≠0 by omega)
  have zp : Z i= -Z j := pair
  have wp : W i= -W j := by dsimp [W,D,E]; ring
  let sg (k : I) : ℤ := if 0≤Z k then 1 else -1
  have fix (k : I) : sg k * (Z k).natAbs = Z k := by
    dsimp [sg]; rw [Int.natCast_natAbs]; split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  let y (k : Fin 6) := (Z (j.succAbove k)).natAbs
  let t (k : Fin 6) := sg (j.succAbove k)*W (j.succAbove k)
  have independent : ¬∃ b : ℝ, ∀ k, b*y k=(t k:ℝ) := by
    rintro ⟨b,h⟩
    have eq (k : I) (hk : k≠j) : (W k:ℝ)=b*Z k := by
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      have e := h l
      dsimp [y,t,sg] at e
      split_ifs at e with h
      · simpa [Nat.cast_natAbs,abs_of_nonneg h] using e.symm
      · simpa [Nat.cast_natAbs,abs_of_neg (lt_of_not_ge h)] using congrArg Neg.neg e.symm
    have all (k : I) : (W k:ℝ)=b*Z k := by
      by_cases h : k=j
      · subst k; have e := eq i ne; rw [wp,zp] at e; push_cast at e; linarith
      · exact eq k h
    apply iw
    refine ⟨((E:ℝ)-b*A)/D,b*B/D,fun k => ?_⟩
    have h := all k
    dsimp [W,Z] at h
    push_cast at h
    field_simp; linarith
  obtain ⟨a,b,h⟩ := plane lower y (fun k => Int.natAbs_pos.mpr (nz _)) t independent
  have hit (k : I) (hk : k≠j) : 1/6 ≤ Gap (a*Z k+b*W k) := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    have e := h l
    norm_num only [Nat.cast_ofNat,Nat.reduceAdd,show (5:ℝ)+1=6 by norm_num] at e
    dsimp [y,t,sg] at e
    split_ifs at e with hp
    · simpa [Nat.cast_natAbs,abs_of_nonneg hp] using e
    · have neg := lt_of_not_ge hp
      have negGap (x : ℝ) : Gap (-x)=Gap x := by simp [Gap]
      simpa only [neg,abs_of_neg neg,Nat.cast_natAbs,Int.cast_neg,Int.cast_mul,Int.cast_one,
        neg_one_mul,Int.cast_abs,mul_neg,←neg_add_rev,add_comm (b*_ : ℝ) (a*_),negGap] using e
  refine ⟨-a*A-b*E,a*B,b*D,fun k => ?_⟩
  have h : 1/6 ≤ Gap (a*Z k+b*W k) := by
    by_cases e : k=j
    · subst k; have hi := hit i ne; rw [zp,wp] at hi
      push_cast at hi
      rwa [mul_neg,mul_neg,←neg_add_rev,add_comm (b*_ : ℝ) (a*_),show ∀ x : ℝ, Gap (-x)=Gap x by simp [Gap]] at hi
    · exact hit k e
  convert h using 2; simp [Z,W]; ring

theorem single (v : I → Nat) (pos : ∀ i, 0<v i) (lower : Holds 6)
    (z : I → Int) (iz : ¬∃ a : ℝ, ∀ i, a*v i=(z i:ℝ)) {c : ℝ}
    (near : ∀ i, |(z i:ℝ)-c*v i| ≤ 1/28) : ∃ t : ℝ, ∀ i, 1/8 ≤ Gap (t*v i) := by
  obtain ⟨t,h⟩ := Staircase.liftPlane lower v pos z iz c _ near
  exact ⟨t,fun i => (by norm_num : (1:ℝ)/8 ≤ 1/((6:ℝ)+1)-(1/28)/2).trans (h i)⟩
end LonelyRunner.EightGeometry
