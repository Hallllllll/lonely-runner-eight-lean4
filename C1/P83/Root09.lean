-- SPDX-License-Identifier: Apache-2.0
import C1.P83.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P83
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch33 : cover 83 mask (layers 83 mask 3 83) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,28,30,32,33,34,35,36,37,38,39,40,41] [33] 8343827171145400874882851155957882960520186110093102201246572651622882068799035981661017800704=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P83
