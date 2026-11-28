-- SPDX-License-Identifier: Apache-2.0
import C1.P83.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P83
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch21 : cover 83 mask (layers 83 mask 3 83) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41] [21] 8376419251386214777477077928495730138782153363619003350844966488898191760753046643674638778368=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P83
