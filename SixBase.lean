import LonelyRunner.Core
import Research07.LRC7.IntCase
import Research07.LRC7.Case4Int
import Research07.LRC7.Case5m

namespace LonelyRunner.UnrestrictedBase

/-- Research07's integer leaves give a common time for the original six indexed speeds. -/
theorem holds_six : Holds 6 := by
  classical
  intro v hv
  let D := Finset.univ.image v
  have pos (d) (hd : d ∈ D) : 0 < d := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact hv i
  have card : D.card ≤ 6 := by
    simpa [D] using (Finset.card_image_le (s := Finset.univ) (f := v))
  obtain ⟨t, _, h⟩ := lrc7_int_of_leaves lrc7_case4 lrc7_hc6 D pos card
  refine ⟨t, fun i => ?_⟩
  exact (by norm_num : (1 : ℝ) / ((6 : ℝ) + 1) ≤ 1 / 7).trans
    (h (v i) (Finset.mem_image_of_mem v (Finset.mem_univ i)))

#print axioms holds_six
end LonelyRunner.UnrestrictedBase
