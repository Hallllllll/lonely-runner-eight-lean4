-- SPDX-License-Identifier: Apache-2.0
import Campaign.P73.Data

namespace LonelyRunner.Seven.Production.P73
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node4 : cover 73 mask (layers 73 mask 3 73) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [4] 7618309381277341840307558462463875625255072287605854153878616226888020425307062272 = true := by
  decide

end LonelyRunner.Seven.Production.P73
