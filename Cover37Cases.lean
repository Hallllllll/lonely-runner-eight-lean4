-- SPDX-License-Identifier: Apache-2.0
import Cover37Tables

namespace LonelyRunner.Seven.Pilot37
open CoverTree
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem branch2 : cover 37 mask (layers 37 mask 3 37) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [2]
    341611615278671839456373218877779214336 = true := by decide

theorem branch11 : cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [11]
    341611615278670630530481546654549868800 = true := by decide

theorem branch13 : cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18] [13]
    341611615278671839456372937402785792256 = true := by decide

theorem branch15 : cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18] [15]
    340282387282885714657649797188324229376 = true := by decide

def pool : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]

def early : ℕ := 87453897547038918486080272721410441412864

theorem checked : cover 37 mask (layers 37 mask 3 37) 6 pool [] (anchor 37 mask &&& early) = true := by
  change (cover 37 mask (layers 37 mask 3 37) 5 [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [2] 341611615278671839456373218877779214336 && (cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] [11] 341611615278670630530481546654549868800 && (cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,12,13,14,15,16,17,18] [13] 341611615278671839456372937402785792256 && (cover 37 mask (layers 37 mask 3 37) 5 [1,3,4,5,6,7,8,9,10,12,14,15,16,17,18] [15] 340282387282885714657649797188324229376 && true)))) = true
  simp only [branch2,branch11,branch13,branch15,Bool.and_self]

end LonelyRunner.Seven.Pilot37
