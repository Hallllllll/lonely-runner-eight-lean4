-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node17 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [17] 454086597499703854959868162920019151292671064914558782538672786856883585024 = true := by
  decide

theorem node19 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [19] 454086597499703861236969525623760095003012623341511462947327975135360647168 = true := by
  decide

end LonelyRunner.Seven.Production.P67
