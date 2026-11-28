-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data
import Campaign.P47.Leaf0019
import Campaign.P47.Leaf0018
import Campaign.P47.Leaf0017
import Campaign.P47.Leaf0016
import Campaign.P47.Join0021

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem treeRoot : cover 47 mask (layers 47 mask 3 47) 6 pool [] (anchor 47 mask &&& early) = true := by
  change (cover 47 mask (layers 47 mask 3 47) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [2] 1467210628443343565224220193086184614476208144384 && (cover 47 mask (layers 47 mask 3 47) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [13] 375611629785154490625367227883444744243727881535744 && (cover 47 mask (layers 47 mask 3 47) 5 [1,3,4,5,6,7,8,9,10,11,12,14,15,16,17,18,19,20,21,22,23] [15] 375605920794043384418922365761113465058417623236864 && (cover 47 mask (layers 47 mask 3 47) 5 [1,3,4,5,6,7,8,9,10,11,12,14,16,17,18,19,20,21,22,23] [17] 375611629785154485433070369348598741026756158882048 && (cover 47 mask (layers 47 mask 3 47) 5 [1,3,4,5,6,7,8,9,10,11,12,14,16,18,19,20,21,22,23] [19] 374150128147822258479168066410939631203950039990528 && true))))) = true
  simp only [node2,node13,node15,node17,node19,Bool.and_self]

end LonelyRunner.Seven.Production.P47
