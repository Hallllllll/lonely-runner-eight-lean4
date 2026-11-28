-- SPDX-License-Identifier: Apache-2.0
import ExtraP23.Row0
import ExtraP23.Row1
import ExtraP23.Row2
import ExtraP23.Row3
import ExtraP23.Row4
import ExtraP23.Row5
import ExtraP23.Row6
import ExtraP23.Row7
import ExtraP23.Row8
import ExtraP23.Row9
import ExtraP23.Row10
import ExtraP23.Row11
import ExtraP23.Row12
import ExtraP23.Row13
import ExtraP23.Row14
import ExtraP23.Row15
import ExtraP23.Row16
import ExtraP23.Row17
import ExtraP23.Row18
import ExtraP23.Row19
import ExtraP23.Row20
import ExtraP23.Row21
import ExtraP23.Row22
import ExtraP23.Tree8
import ExtraP23.Tree16

namespace LonelyRunner.Seven.ExtraP23
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem facts (r : Point 46) : At r := by
  apply forall_of_blocks (N := 368) (B := 16) (blocks := 23) (by decide) (by decide) (by decide) At _ r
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
  · exact block13 k
  · exact block14 k
  · exact block15 k
  · exact block16 k
  · exact block17 k
  · exact block18 k
  · exact block19 k
  · exact block20 k
  · exact block21 k
  · exact block22 k

theorem grid : DoubleGrid 23 := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK 46 mask (2^i*23) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK 46 mask 368 := levels 4 (by decide)
  apply doubleGrid_of_anchors (by decide) pool
  · refine ⟨?_,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom odds
    rcases hA with rfl | rfl
    · exact Extra.solve_of_checked (by decide) 4 23 (by decide) mask last levels pool early root8 ys len dom odds
    · exact Extra.solve_of_checked (by decide) 4 23 (by decide) mask last levels pool early root16 ys len dom odds

#print axioms grid

end LonelyRunner.Seven.ExtraP23
