-- SPDX-License-Identifier: Apache-2.0
import C1.P103.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P103
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch44 : cover 103 mask (layers 103 mask 3 103) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,27,28,29,30,31,32,33,34,35,36,37,39,41,43,44,45,46,47,48,49,50,51] [44] 39402609781048083014066419934034251761500547938444195368950470621372837728960523542010636929844382670850437377228800=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P103
