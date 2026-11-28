-- SPDX-License-Identifier: Apache-2.0
import GuardP19.Row0
import GuardP19.Row1
import GuardP19.Row2
import GuardP19.Row3
import GuardP19.Row4
import GuardP19.Row5
import GuardP19.Row6
import GuardP19.Row7
import GuardP19.Row8
import GuardP19.Row9
import GuardP19.Row10
import GuardP19.Row11
import GuardP19.Row12
import GuardP19.Row13
import GuardP19.Row14
import GuardP19.Row15
import GuardP19.Row16
import GuardP19.Row17
import GuardP19.Row18
import GuardP19.Tree8
import GuardP19.Tree16

namespace LonelyRunner.Seven.GuardP19
open CoverTree Guarded
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

private theorem facts (r : Point 38) : At r := by
  apply forall_of_blocks (N := 304) (B := 16) (blocks := 19) (by decide) (by decide) (by decide) At _ r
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

theorem grid : Guarded.Grid 19 38 := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK 38 mask (2^i*19) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK 38 mask 304 := levels 4 (by decide)
  apply grid_of_anchors (by decide) (by decide) (by decide) [8, 16] pool
  · refine ⟨?_,fun r => (facts r).cls,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom admiss odds
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with rfl | rfl
    · exact Guarded.solve_of_checked (by decide) 4 19 (by decide) mask last levels pool early root8 ys len dom admiss odds
    · exact Guarded.solve_of_checked (by decide) 4 19 (by decide) mask last levels pool early root16 ys len dom admiss odds

#print axioms grid

end LonelyRunner.Seven.GuardP19
