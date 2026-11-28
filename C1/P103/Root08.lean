-- SPDX-License-Identifier: Apache-2.0
import C1.P103.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P103
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch40 : cover 103 mask (layers 103 mask 3 103) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,44,45,46,47,48,49,50,51] [40] 39556523858578893921762803804496952380860033273992092250348166226935903111009692981208652853552186397924815922069504=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P103
