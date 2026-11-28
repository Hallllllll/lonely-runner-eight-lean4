-- SPDX-License-Identifier: Apache-2.0
import Campaign.P53.Data
import Campaign.P53.Leaf0017
import Campaign.P53.Leaf0016

namespace LonelyRunner.Seven.Production.P53
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem treeRoot : cover 53 mask (layers 53 mask 3 53) 6 pool [] (anchor 53 mask &&& early) = true := by
  change (cover 53 mask (layers 53 mask 3 53) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [2] 24616083775308875468447906170802583377296100339157565440 && (cover 53 mask (layers 53 mask 3 53) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [4] 6301717819161989639304237329299240836965387207209664970752 && (cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26] [15] 6301717445017548181847891738611700803383104519454247158016 && (cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,17,18,19,20,21,22,23,24,25,26] [17] 6301622038184976530479766093165038956555510910192879468800 && (cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,19,20,21,22,23,24,25,26] [19] 6301622038190685434138304000928715973521954526006668755200 && (cover 53 mask (layers 53 mask 3 53) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26] [21] 6277197890508135417569174548948277927743028296059304608000 && true)))))) = true
  simp only [node2,node4,node15,node17,node19,node21,Bool.and_self]

end LonelyRunner.Seven.Production.P53
