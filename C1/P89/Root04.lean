-- SPDX-License-Identifier: Apache-2.0
import C1.P89.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P89
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch25 : cover 89 mask (layers 89 mask 3 89) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [25] 140532995087064329363557238554515946525655186677143285584947320564899813721108314654449864369602887680=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P89
