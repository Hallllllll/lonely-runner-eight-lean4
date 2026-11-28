-- SPDX-License-Identifier: Apache-2.0
import C1.P79.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P79
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch29 : cover 79 mask (layers 79 mask 3 79) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28,29,30,31,32,33,34,35,36,37,38,39] [29] 127814022014873997421871200336256326899656833134554209523341909475366482663455386991919104=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P79
