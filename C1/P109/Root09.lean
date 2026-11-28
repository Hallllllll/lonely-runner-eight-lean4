-- SPDX-License-Identifier: Apache-2.0
import C1.P109.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P109
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch42 : cover 109 mask (layers 109 mask 3 109) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54] [42] 663638258070945279415659230498259336118277937685322138002187025077998537330823627436397188258332057879997958264844214927360=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P109
