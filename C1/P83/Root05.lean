-- SPDX-License-Identifier: Apache-2.0
import C1.P83.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P83
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch25 : cover 83 mask (layers 83 mask 3 83) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41] [25] 8376419748709421544488875357891896524834052841370585253426292484745690820196509435088882171904=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P83
