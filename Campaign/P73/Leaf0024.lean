-- SPDX-License-Identifier: Apache-2.0
import Campaign.P73.Data

namespace LonelyRunner.Seven.Production.P73
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node19 : cover 73 mask (layers 73 mask 3 73) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [19] 7618308928964493257041170064619788242715435284178412929172080426245991901702455296 = true := by
  decide

end LonelyRunner.Seven.Production.P73
