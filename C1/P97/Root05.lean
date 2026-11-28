-- SPDX-License-Identifier: Apache-2.0
import C1.P97.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P97
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch21 : cover 97 mask (layers 97 mask 3 97) 5 [1,3,5,6,7,8,9,10,11,12,13,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48] [21] 2357752413155812722131148404554409816990263676093363018125323199771625747848559483813943105070581012276248576=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P97
