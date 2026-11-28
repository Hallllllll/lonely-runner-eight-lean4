-- SPDX-License-Identifier: Apache-2.0
import Campaign.P59.Data

namespace LonelyRunner.Seven.Production.P59
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node17 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29] [17] 105725274745931748665965241128609786741688533243802417065686532352 = true := by
  decide

theorem node19 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,19,20,21,22,23,24,25,26,27,28,29] [19] 105723674084989599201080716054916021166084309461171482927283896576 = true := by
  decide

theorem node21 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29] [21] 105723674084989597745287982382551010726076493711332360560117350656 = true := by
  decide

theorem node23 : cover 59 mask (layers 59 mask 3 59) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,20,22,23,24,25,26,27,28,29] [23] 105725281023033858197042948042633650947367631968567322572845285632 = true := by
  decide

end LonelyRunner.Seven.Production.P59
