-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 67 mask (layers 67 mask 3 67) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [2] 6928811605755684702236744286580911330718545248544174895275941784715264 = true := by
  decide

theorem node4 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [4] 454086624459650528387609694435194338732466321423356164820971614256513417216 = true := by
  decide

end LonelyRunner.Seven.Production.P67
