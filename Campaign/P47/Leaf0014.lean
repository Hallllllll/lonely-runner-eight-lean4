-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2_7_5 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [5,7,2] 341611594917032864364546504738306260992 = true := by
  decide

theorem node2_7_10 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [10,7,2] 341611594917034073290366118267969339392 = true := by
  decide

theorem node2_7_15 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23] [15,7,2] 1329227996095614549357994805341192192 = true := by
  decide

theorem node2_7_20 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19,20,21,22,23] [20,7,2] 341611594917034078012732602237126180864 = true := by
  decide

theorem node2_7_22 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,7,8,9,11,12,13,14,16,17,18,19,21,22,23] [22,7,2] 340282366921249162139828795176845836288 = true := by
  decide

theorem node2_12_5 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,5,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [5,12,2] 1334440575362539362096165266151964672 = true := by
  decide

theorem node2_12_10 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23] [10,12,2] 1329248278505213460287248299485822976 = true := by
  decide

theorem node2_12_15 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,12,13,14,15,16,17,18,19,20,21,22,23] [15,12,2] 1334440575363753010282262764955107328 = true := by
  decide

theorem node2_12_20 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,12,13,14,16,17,18,19,20,21,22,23] [20,12,2] 1329248278505218182581674674604736512 = true := by
  decide

theorem node2_12_22 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,12,13,14,16,17,18,19,21,22,23] [22,12,2] 5192297169233485708031757440253952 = true := by
  decide

theorem node2_14_5 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,5,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23] [5,14,2] 341616807496301002843845459181869989888 = true := by
  decide

theorem node2_14_10 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,10,11,13,14,15,16,17,18,19,20,21,22,23] [10,14,2] 341611615199442468016216927586029142016 = true := by
  decide

theorem node2_14_15 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,14,15,16,17,18,19,20,21,22,23] [15,14,2] 1334440575362544102837334619746992128 = true := by
  decide

theorem node2_14_20 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,14,16,17,18,19,20,21,22,23] [20,14,2] 341611615199442472738583411555185983488 = true := by
  decide

theorem node2_14_22 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,14,16,17,18,19,21,22,23] [22,14,2] 340287559218106488041637711043983572992 = true := by
  decide

theorem node2_19_5 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,5,6,8,9,10,11,13,15,16,17,18,19,20,21,22,23] [5,19,2] 340287579500516086971013708616132722688 = true := by
  decide

end LonelyRunner.Seven.Production.P47
