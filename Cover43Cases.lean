-- SPDX-License-Identifier: Apache-2.0
import Cover43Tables

namespace LonelyRunner.Seven.Pilot43
open CoverTree
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem branch2 : cover 43 mask (layers 43 mask 3 43) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [2]
    22387858818903037670612875344149162452058112 = true := by decide

theorem branch11 : cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [11]
    5731378629642742482675594220431048036434641152 = true := by decide

theorem branch13 : cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] [13]
    5731378629642722279492944175580033537502413056 = true := by decide

theorem branch15 : cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18,19,20,21] [15]
    5731291517351618504798575301614096678974980352 = true := by decide

theorem branch17 : cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21] [17]
    5709077883114983942976096236146059657022079232 = true := by decide

def pool : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]

def early : ℕ := 1467233015960545660765588589469425149363915653376

theorem checked : cover 43 mask (layers 43 mask 3 43) 6 pool [] (anchor 43 mask &&& early) = true := by
  change (cover 43 mask (layers 43 mask 3 43) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [2] 22387858818903037670612875344149162452058112 && (cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] [11] 5731378629642742482675594220431048036434641152 && (cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,20,21] [13] 5731378629642722279492944175580033537502413056 && (cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18,19,20,21] [15] 5731291517351618504798575301614096678974980352 && (cover 43 mask (layers 43 mask 3 43) 5 [1,3,4,5,6,7,8,9,10,12,14,16,17,18,19,20,21] [17] 5709077883114983942976096236146059657022079232 && true))))) = true
  simp only [branch2,branch11,branch13,branch15,branch17,Bool.and_self]

end LonelyRunner.Seven.Pilot43
