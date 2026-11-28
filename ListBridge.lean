import LonelyRunner.Core
import Conjectures.LonelinessCoalescenceValue

namespace LonelyRunner.UnrestrictedBase

/-- A list bound gives the original indexed statement even with repeated speeds. -/
theorem holds_of_list_bound {k : ℕ} (hk : 0 < k)
    (bound : Loneliness.CoordinateSubspace.LonelyRunnerBound k) : Holds k := by
  classical
  intro v hv
  let speeds := Finset.univ.image v
  have mem (i : Fin k) : v i ∈ speeds.toList :=
    Finset.mem_toList.mpr (Finset.mem_image_of_mem v (Finset.mem_univ i))
  have ne : speeds.toList ≠ [] := by
    intro he
    have h := mem ⟨0,hk⟩
    simp [he] at h
  have card : speeds.toList.length ≤ k := by
    simpa [speeds] using (Finset.card_image_le (s := Finset.univ) (f := v))
  have pos (a) (ha : a ∈ speeds.toList) : 0 < a := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_toList.mp ha)
    exact hv i
  have low := bound _ ne speeds.nodup_toList card pos
  obtain ⟨t, _, hmax⟩ := Loneliness.value_max speeds.toList
  refine ⟨t, fun i => (gap_ge_iff _ _).mpr fun z => ?_⟩
  rw [← hmax] at low
  simpa only [mul_comm (v i : ℝ) t] using
    low.trans ((Loneliness.clearance_le_of_mem (mem i) t).trans
      (Loneliness.distance_le_int ((v i : ℝ)*t) z))

#print axioms holds_of_list_bound
end LonelyRunner.UnrestrictedBase
