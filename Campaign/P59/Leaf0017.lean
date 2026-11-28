-- SPDX-License-Identifier: Apache-2.0
import Campaign.P59.Data

namespace LonelyRunner.Seven.Production.P59
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 59 mask (layers 59 mask 3 59) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [2] 1613215146369988608478808522431907779200897372504390123913216 = true := by
  decide

theorem node4 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [4] 105725281023033858197065248447549814649571913149284979231269388288 = true := by
  decide

theorem node15 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [15] 105725274745932121348882847280857493441402105468052601460714701056 = true := by
  decide

end LonelyRunner.Seven.Production.P59
