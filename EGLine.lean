import EGPlane
namespace LonelyRunner.EightGeometry

private def coeff (b : ℝ) : Fin 3 → ℝ := ![1,b,b-1]
private theorem pair (b : ℝ) : ∃ i j : Fin 3,
    coeff b j ≠ 0 ∧ 2*|coeff b i| ≤ |coeff b j| := by
  by_cases h1 : b ≤ -1
  · exact ⟨0,2,by simp [coeff]; linarith,by simp [coeff,abs_of_nonpos (show b-1≤0 by linarith)]; linarith⟩
  by_cases h2 : b ≤ 0
  · exact ⟨1,2,by simp [coeff]; linarith,by simp [coeff,abs_of_nonpos h2,abs_of_nonpos (show b-1≤0 by linarith)]; linarith⟩
  by_cases h3 : b ≤ 1/2
  · exact ⟨1,0,by simp [coeff],by simp [coeff,abs_of_nonneg (le_of_not_ge h2)]; linarith⟩
  by_cases h4 : b ≤ 1
  · exact ⟨2,0,by simp [coeff],by simp [coeff,abs_of_nonpos (show b-1≤0 by linarith)]; linarith⟩
  by_cases h5 : b ≤ 2
  · exact ⟨2,1,by simp [coeff]; linarith,by simp [coeff,abs_of_nonneg (show 0≤b-1 by linarith),abs_of_nonneg (show 0≤b by linarith)]; linarith⟩
  exact ⟨0,1,by simp [coeff]; linarith,by simp [coeff,abs_of_nonneg (show 0≤b by linarith)]; linarith⟩

theorem collinear (v : I → Nat) (hv : ∀ i,0<v i) (lower : LonelyRunner.Holds 6)
    (z w : I → ℤ) (c d : ℝ) (iz : ¬∃ b : ℝ, ∀ i,b*v i=(z i:ℝ))
    (iw : ¬∃ b : ℝ, ∀ i,b*v i=(w i:ℝ)) (idiff : ¬∃ b : ℝ, ∀ i,b*v i=((w i-z i:ℤ):ℝ))
    (near : ∀ i, |(z i:ℝ)-c*v i|≤1/16 ∧ |(w i:ℝ)-d*v i|≤1/16 ∧
      |((z i:ℝ)-c*v i)-((w i:ℝ)-d*v i)|≤1/16)
    (dep : ¬Independent v z w) : ∃ T : ℝ, ∀ i, 1/8≤Gap (T*v i) := by
  classical
  obtain ⟨a,b,eq⟩ := Classical.not_not.mp dep
  let X : Fin 3 → I → ℤ := ![z,w,fun i => w i-z i]
  let off : Fin 3 → ℝ := ![0,a,a]
  let fit : Fin 3 → ℝ := ![c,d,d-c]
  have calcX (j : Fin 3) i : (X j i:ℝ)=coeff b j*z i+off j*v i := by
    fin_cases j <;> simp [X,coeff,off,eq i] <;> ring
  have nonpar (j : Fin 3) : ¬∃ s : ℝ,∀ i,s*v i=(X j i:ℝ) := by
    fin_cases j
    · exact iz
    · exact iw
    · exact idiff
  have error (j : Fin 3) i : |(X j i:ℝ)-fit j*v i|≤1/16 := by
    fin_cases j
    · exact (near i).1
    · exact (near i).2.1
    · change |((w i-z i:ℤ):ℝ)-(d-c)*v i|≤_
      rw [Int.cast_sub,show (w i:ℝ)-z i-(d-c)*v i = -(((z i:ℝ)-c*v i)-((w i:ℝ)-d*v i)) by ring,abs_neg]
      exact (near i).2.2
  obtain ⟨i,j,hj,small⟩ := pair b
  let q := coeff b i / coeff b j
  have qeq : q*coeff b j=coeff b i := div_mul_cancel₀ _ hj
  have qabs : |q|≤1/2 := by
    rw [show |q|=|coeff b i|/|coeff b j| from abs_div ..,div_le_iff₀ (abs_pos.mpr hj)]; linarith
  apply single v hv lower (X i) (nonpar i) (c:=off i+q*(fit j-off j))
  intro k
  have same : (X i k:ℝ)-(off i+q*(fit j-off j))*v k=q*((X j k:ℝ)-fit j*v k) := by
    rw [calcX,calcX,←qeq]; ring
  rw [same,abs_mul]
  have h := mul_le_mul qabs (error j k) (abs_nonneg _) (by norm_num)
  linarith
end LonelyRunner.EightGeometry
