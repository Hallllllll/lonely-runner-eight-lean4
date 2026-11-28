-- SPDX-License-Identifier: Apache-2.0
import C1.P113.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P113
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch48 : cover 113 mask (layers 113 mask 3 113) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,29,30,31,32,33,34,35,36,37,38,39,41,43,45,47,48,49,50,51,52,53,54,55,56] [48] 43323627618982716710120545546119915662109722272533323831436408220091898467522401594004099652837874344301981688819522101946941440=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P113
