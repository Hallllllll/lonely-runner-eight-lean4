-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Data

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node21 : cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26] [21] 6277197890508135417569174548948277927743028296059304608000 = true := by
  decide

end LonelyRunner.Seven.Production.P53
