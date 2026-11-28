-- SPDX-License-Identifier: Apache-2.0
import C1.P113.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P113
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch42 : cover 113 mask (layers 113 mask 3 113) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,26,28,29,30,31,32,33,34,35,36,37,38,39,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56] [42] 43492196891024383418061630008277358084892147817490952052723952195263377354535684977814738064348199337622420048525656125471784960=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P113
