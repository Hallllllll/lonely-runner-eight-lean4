-- SPDX-License-Identifier: Apache-2.0
import C1.P127.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P127
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch21 : cover 127 mask (layers 127 mask 3 127) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] [21] 12242151174859469010842212706876091473829285726856329176821727143253665239726928832174792370420841849030744869583037363730508288733511963181056=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P127
