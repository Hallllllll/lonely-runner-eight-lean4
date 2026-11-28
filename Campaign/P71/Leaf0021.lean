-- SPDX-License-Identifier: Apache-2.0
import Campaign.P71.Data

namespace LonelyRunner.Seven.Production.P71
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node19 : cover 71 mask (layers 71 mask 3 71) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [19] 29759019253767551785317070564921042114116396930946702345053516163823886143651840 = true := by
  decide

theorem node21 : cover 71 mask (layers 71 mask 3 71) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35] [21] 29759021020614616563695123142262671687742571866553397392653814254597618207358976 = true := by
  decide

end LonelyRunner.Seven.Production.P71
