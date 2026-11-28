-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node17 : cover 47 mask (layers 47 mask 3 47) 5 [1,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21,22,23] [17] 375611629785154485433070369348598741026756158882048 = true := by
  decide

end LonelyRunner.Seven.Production.P47
