-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Data

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 53 mask (layers 53 mask 3 53) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2] 24616083775308875468447906170802583377296100339157565440 = true := by
  decide

theorem node4 : cover 53 mask (layers 53 mask 3 53) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4] 6301717819161989639304237329299240836965387207209664970752 = true := by
  decide

theorem node15 : cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [15] 6301717445017548181847891738611700803383104519454247158016 = true := by
  decide

theorem node17 : cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26] [17] 6301622038184976530479766093165038956555510910192879468800 = true := by
  decide

theorem node19 : cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,19,20,21,22,23,24,25,26] [19] 6301622038190685434138304000928715973521954526006668755200 = true := by
  decide

end LonelyRunner.Seven.Production.P53
