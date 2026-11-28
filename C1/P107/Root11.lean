-- SPDX-License-Identifier: Apache-2.0
import C1.P107.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P107
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch46 : cover 107 mask (layers 107 mask 3 107) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,27,28,29,30,31,32,33,34,35,36,37,39,41,43,45,46,47,48,49,50,51,52,53] [46] 2582289434610767168409856888453169364375644900338332149720660509399932886194805522973390914399824383862733546720086523904=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P107
