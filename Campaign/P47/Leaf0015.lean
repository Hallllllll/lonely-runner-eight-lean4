-- SPDX-License-Identifier: Apache-2.0
import Campaign.P47.Data

namespace LonelyRunner.Seven.Production.P47
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node2_19_10 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,10,11,13,15,16,17,18,19,20,21,22,23] [10,19,2] 340282387203657552143385178119803502592 = true := by
  decide

theorem node2_19_15 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,15,16,17,18,19,20,21,22,23] [15,19,2] 5212579577628230005584053992947712 = true := by
  decide

theorem node2_19_20 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,16,17,18,19,20,21,22,23] [20,19,2] 340282387203657556865679603395410788352 = true := by
  decide

theorem node2_19_22 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,16,17,18,19,21,22,23] [22,19,2] 340287559218106488041709767538526650368 = true := by
  decide

theorem node2_21_5 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,5,6,8,9,10,11,13,15,16,17,18,20,21,22,23] [5,21,2] 341616807495991517834096171707199913984 = true := by
  decide

theorem node2_21_10 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,10,11,13,15,16,17,18,20,21,22,23] [10,21,2] 341611615199134191932287254740533772288 = true := by
  decide

theorem node2_21_15 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,15,16,17,18,20,21,22,23] [15,21,2] 1334440575054263296541178904589631488 = true := by
  decide

theorem node2_21_20 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,16,17,18,20,21,22,23] [20,21,2] 341611615199134191932215198246007472128 = true := by
  decide

theorem node2_21_22 : cover 47 mask (layers 47 mask 3 47) 3 [1,2,3,4,6,8,9,11,13,16,17,18,21,22,23] [22,21,2] 340287559217798207235341555328842989568 = true := by
  decide

end LonelyRunner.Seven.Production.P47
