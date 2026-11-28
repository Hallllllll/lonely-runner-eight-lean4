import LonelyRunner.Core
namespace LonelyRunner.EightGeometry
/-- In a triangle of diameter one, a point with barycentric coordinates
is within two thirds of a vertex: choose a largest coordinate. -/
private theorem lowerRound {x y : ℝ} (px : 0≤x) (py : 0≤y) (tri : x+y≤1) :
    ∃ a b : ℤ, ∀ u v : ℝ, |u|≤1 → |v|≤1 → |u-v|≤1 →
      |(x-a)*u+(y-b)*v|≤2/3 := by
  have hc {c t : ℝ} (h : 0≤c) (ht : |t|≤1) : |c*t|≤c := by
    rw [abs_mul,abs_of_nonneg h]; simpa using mul_le_mul_of_nonneg_left ht h
  by_cases h : x+y≤2/3
  · refine ⟨0,0,fun u v hu hv _ => ?_⟩
    simp only [Int.cast_zero,sub_zero]
    linarith [abs_add_le (x*u) (y*v),hc px hu,hc py hv]
  by_cases big : 1/3≤x
  · refine ⟨1,0,fun u v hu hv hd => ?_⟩
    rw [Int.cast_one,Int.cast_zero,sub_zero,show (x-1)*u+y*v=(1-x-y)*(-u)+y*(v-u) by ring]
    linarith [abs_add_le ((1-x-y)*(-u)) (y*(v-u)),hc (show 0≤1-x-y by linarith) (show |(-u)|≤1 by simpa using hu),
      hc py (show |v-u|≤1 by rwa [abs_sub_comm])]
  · refine ⟨0,1,fun u v hu hv hd => ?_⟩
    rw [Int.cast_zero,Int.cast_one,sub_zero,show x*u+(y-1)*v=(1-x-y)*(-v)+x*(u-v) by ring]
    linarith [abs_add_le ((1-x-y)*(-v)) (x*(u-v)),hc (show 0≤1-x-y by linarith) (show |(-v)|≤1 by simpa using hv),hc px hd]

theorem triangleRound (x y : ℝ) : ∃ a b : ℤ, ∀ u v : ℝ, |u|≤1 → |v|≤1 → |u-v|≤1 →
      |(x-a)*u+(y-b)*v|≤2/3 := by
  let f := x-⌊x⌋
  let g := y-⌊y⌋
  have pf : 0≤f := sub_nonneg.mpr (Int.floor_le _)
  have pg : 0≤g := sub_nonneg.mpr (Int.floor_le _)
  have lf : f≤1 := (Int.fract_lt_one x).le
  have lg : g≤1 := (Int.fract_lt_one y).le
  by_cases h : f+g≤1
  · obtain ⟨a,b,ok⟩ := lowerRound pf pg h
    refine ⟨⌊x⌋+a,⌊y⌋+b,fun u v hu hv hd => ?_⟩
    simpa only [Int.cast_add,←sub_sub,f,g] using ok u v hu hv hd
  · obtain ⟨a,b,ok⟩ := lowerRound (sub_nonneg.mpr lf) (sub_nonneg.mpr lg) (show 1-f+(1-g)≤1 by linarith)
    refine ⟨⌊x⌋+1-a,⌊y⌋+1-b,fun u v hu hv hd => ?_⟩
    have e := ok u v hu hv hd
    rw [←abs_neg] at e
    convert e using 2 <;> simp only [f,g,Int.cast_sub,Int.cast_add,Int.cast_one] <;> ring
end LonelyRunner.EightGeometry
