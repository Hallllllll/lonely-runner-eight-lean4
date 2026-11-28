-- SPDX-License-Identifier: Apache-2.0
import C1.P79.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P79
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch21 : cover 79 mask (layers 79 mask 3 79) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] [21] 127814014455966412009870067986457930335247713302271317166036840636018364386884821920579584=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P79
