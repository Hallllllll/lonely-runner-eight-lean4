-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node27 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,27,28,29,30,31,32,33] [27] 452319777289559852389469208775054055947264017627040944538470909777796988928 = true := by
  decide

end LonelyRunner.Seven.Production.P67
