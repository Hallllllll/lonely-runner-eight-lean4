-- SPDX-License-Identifier: Apache-2.0
import C1.P113.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P113
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch19 : cover 113 mask (layers 113 mask 3 113) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] [19] 169893976315886166691662341304312356936223195816038908819448163663413087473556120883032764284002677978671726327802154708959232=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P113
