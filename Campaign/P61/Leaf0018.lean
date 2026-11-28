-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 61 mask (layers 61 mask 3 61) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [2] 412989354476671499147220763884594909944956228034822420522074112 = true := by
  decide

theorem node4 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [4] 27065671948173673652864080248354894576808879292717628381749468790784 = true := by
  decide

theorem node17 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30] [17] 27065670341235629393873782492759889636783072396410440108054769893632 = true := by
  decide

end LonelyRunner.Seven.Production.P61
