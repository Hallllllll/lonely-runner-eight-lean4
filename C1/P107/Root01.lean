-- SPDX-License-Identifier: Apache-2.0
import C1.P107.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P107
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch4 : cover 107 mask (layers 107 mask 3 107) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53] [4] 2592376348197053329222648329391092652644356462080976204738853878417251834337381431421287356498383797075331954185536012288=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P107
