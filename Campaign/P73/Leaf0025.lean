-- SPDX-License-Identifier: Apache-2.0
import Campaign.P73.Data

namespace LonelyRunner.Seven.Production.P73
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node21 : cover 73 mask (layers 73 mask 3 73) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [21] 7618308928964493257041163812037607365469649360013586030501332828905395508964556800 = true := by
  decide

theorem node23 : cover 73 mask (layers 73 mask 3 73) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36] [23] 7618193589188104524110527953338828437269283445070280343037035930845875290555613184 = true := by
  decide

end LonelyRunner.Seven.Production.P73
