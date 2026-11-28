-- SPDX-License-Identifier: Apache-2.0
import ExtraP41.Row0
import ExtraP41.Row1
import ExtraP41.Row2
import ExtraP41.Row3
import ExtraP41.Row4
import ExtraP41.Row5
import ExtraP41.Row6
import ExtraP41.Row7
import ExtraP41.Row8
import ExtraP41.Row9
import ExtraP41.Row10
import ExtraP41.Row11
import ExtraP41.Row12
import ExtraP41.Row13
import ExtraP41.Row14
import ExtraP41.Row15
import ExtraP41.Row16
import ExtraP41.Row17
import ExtraP41.Row18
import ExtraP41.Row19
import ExtraP41.Row20
import ExtraP41.Row21
import ExtraP41.Row22
import ExtraP41.Row23
import ExtraP41.Row24
import ExtraP41.Row25
import ExtraP41.Row26
import ExtraP41.Row27
import ExtraP41.Row28
import ExtraP41.Row29
import ExtraP41.Row30
import ExtraP41.Row31
import ExtraP41.Row32
import ExtraP41.Row33
import ExtraP41.Row34
import ExtraP41.Row35
import ExtraP41.Row36
import ExtraP41.Row37
import ExtraP41.Row38
import ExtraP41.Row39
import ExtraP41.Row40
import ExtraP41.Tree8
import ExtraP41.Tree16

namespace LonelyRunner.Seven.ExtraP41
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem facts (r : Point 82) : At r := by
  apply forall_of_blocks (N := 656) (B := 16) (blocks := 41) (by decide) (by decide) (by decide) At _ r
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
  · exact block29 k
  · exact block30 k
  · exact block31 k
  · exact block32 k
  · exact block33 k
  · exact block34 k
  · exact block35 k
  · exact block36 k
  · exact block37 k
  · exact block38 k
  · exact block39 k
  · exact block40 k

theorem grid : DoubleGrid 41 := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK 82 mask (2^i*41) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK 82 mask 656 := levels 4 (by decide)
  apply doubleGrid_of_anchors (by decide) pool
  · refine ⟨?_,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom odds
    rcases hA with rfl | rfl
    · exact Extra.solve_of_checked (by decide) 4 41 (by decide) mask last levels pool early root8 ys len dom odds
    · exact Extra.solve_of_checked (by decide) 4 41 (by decide) mask last levels pool early root16 ys len dom odds

#print axioms grid

end LonelyRunner.Seven.ExtraP41
