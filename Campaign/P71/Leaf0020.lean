-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 71 mask (layers 71 mask 3 71) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [2] 454086624354339843657096766727551853352499825183786970959694700282774552576 = true := by
  decide

theorem node4 : cover 71 mask (layers 71 mask 3 71) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [4] 29759021020614616563701400243999514161152627452688363573504217612145984104562688 = true := by
  decide

end LonelyRunner.Seven.Production.P71
