-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data
import Campaign.P47.Join0020

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2 : cover 47 mask (layers 47 mask 3 47) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [2] 1467210628443343565224220193086184614476208144384 = true := by
  change (cover 47 mask (layers 47 mask 3 47) 4 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [7,2] 5708991112435434441267221890530582782657167360 && (cover 47 mask (layers 47 mask 3 47) 4 [1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [12,2] 5708990772158280099596896888080243310502871040 && (cover 47 mask (layers 47 mask 3 47) 4 [1,2,3,4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23] [14,2] 5708991112440647020534151444009922597046190080 && (cover 47 mask (layers 47 mask 3 47) 4 [1,2,3,4,5,6,8,9,10,11,13,15,16,17,18,19,20,21,22,23] [19,2] 5708991111111419024749235571178172031308922880 && (cover 47 mask (layers 47 mask 3 47) 4 [1,2,3,4,5,6,8,9,10,11,13,15,16,17,18,20,21,22,23] [21,2] 5708991112440647020225870637713766881905606656 && true))))) = true
  simp only [node2_7,node2_12,node2_14,node2_19,node2_21,Bool.and_self]

end LonelyRunner.Seven.Production.P47
