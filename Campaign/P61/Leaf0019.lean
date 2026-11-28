-- SPDX-License-Identifier: Apache-2.0
import Campaign.P61.Data

namespace LonelyRunner.Seven.Production.P61
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node19 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30] [19] 27065260572034343351347832602400722503433094833747460000690649235712 = true := by
  decide

theorem node21 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30] [21] 27065260572034343349892039955840643445036053952764098235812051747072 = true := by
  decide

theorem node23 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,24,25,26,27,28,29,30] [23] 27065671941896571543332980414920249197232591279046677513348931715328 = true := by
  decide

theorem node25 : cover 61 mask (layers 61 mask 3 61) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,25,26,27,28,29,30] [25] 26960359656505116466166162220671229336707613360704623847669256749312 = true := by
  decide

end LonelyRunner.Seven.Production.P61
