-- SPDX-License-Identifier: Apache-2.0
import ExtraP29.Row0
import ExtraP29.Row1
import ExtraP29.Row2
import ExtraP29.Row3
import ExtraP29.Row4
import ExtraP29.Row5
import ExtraP29.Row6
import ExtraP29.Row7
import ExtraP29.Row8
import ExtraP29.Row9
import ExtraP29.Row10
import ExtraP29.Row11
import ExtraP29.Row12
import ExtraP29.Row13
import ExtraP29.Row14
import ExtraP29.Row15
import ExtraP29.Row16
import ExtraP29.Row17
import ExtraP29.Row18
import ExtraP29.Row19
import ExtraP29.Row20
import ExtraP29.Row21
import ExtraP29.Row22
import ExtraP29.Row23
import ExtraP29.Row24
import ExtraP29.Row25
import ExtraP29.Row26
import ExtraP29.Row27
import ExtraP29.Row28
import ExtraP29.Tree8
import ExtraP29.Tree16

namespace LonelyRunner.Seven.ExtraP29
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem facts (r : Point 58) : At r := by
  apply forall_of_blocks (N := 464) (B := 16) (blocks := 29) (by decide) (by decide) (by decide) At _ r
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
  · exact block23 k
  · exact block24 k
  · exact block25 k
  · exact block26 k
  · exact block27 k
  · exact block28 k

theorem grid : DoubleGrid 29 := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK 58 mask (2^i*29) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK 58 mask 464 := levels 4 (by decide)
  apply doubleGrid_of_anchors (by decide) pool
  · refine ⟨?_,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom odds
    rcases hA with rfl | rfl
    · exact Extra.solve_of_checked (by decide) 4 29 (by decide) mask last levels pool early root8 ys len dom odds
    · exact Extra.solve_of_checked (by decide) 4 29 (by decide) mask last levels pool early root16 ys len dom odds

#print axioms grid

end LonelyRunner.Seven.ExtraP29
