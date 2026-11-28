-- SPDX-License-Identifier: Apache-2.0
import C1.P101.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P101
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch23 : cover 101 mask (layers 101 mask 3 101) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50] [23] 154517662184415256296444773286951715518031304238699493631508681069323373159941852607926916281974937713744751427584=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P101
