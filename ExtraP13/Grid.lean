-- SPDX-License-Identifier: Apache-2.0
import ExtraP13.Row0
import ExtraP13.Row1
import ExtraP13.Row2
import ExtraP13.Row3
import ExtraP13.Row4
import ExtraP13.Row5
import ExtraP13.Row6
import ExtraP13.Row7
import ExtraP13.Row8
import ExtraP13.Row9
import ExtraP13.Row10
import ExtraP13.Row11
import ExtraP13.Row12
import ExtraP13.Tree8
import ExtraP13.Tree16

namespace LonelyRunner.Seven.ExtraP13
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem facts (r : Point 26) : At r := by
  apply forall_of_blocks (N := 208) (B := 16) (blocks := 13) (by decide) (by decide) (by decide) At _ r
  intro b k
  fin_cases b
  · exact block0 k
  · exact block1 k
  · exact block2 k
  · exact block3 k
  · exact block4 k
  · exact block5 k
  · exact block6 k
  · exact block7 k
  · exact block8 k
  · exact block9 k
  · exact block10 k
  · exact block11 k
  · exact block12 k

theorem grid : DoubleGrid 13 := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK 26 mask (2^i*13) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK 26 mask 208 := levels 4 (by decide)
  apply doubleGrid_of_anchors (by decide) pool
  · refine ⟨?_,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom odds
    rcases hA with rfl | rfl
    · exact Extra.solve_of_checked (by decide) 4 13 (by decide) mask last levels pool early root8 ys len dom odds
    · exact Extra.solve_of_checked (by decide) 4 13 (by decide) mask last levels pool early root16 ys len dom odds

#print axioms grid

end LonelyRunner.Seven.ExtraP13
