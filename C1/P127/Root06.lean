-- SPDX-License-Identifier: Apache-2.0
import C1.P127.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P127
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch27 : cover 127 mask (layers 127 mask 3 127) 5 [1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,20,22,24,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63] [27] 3133990514696149860697794440989166738454906706612615866915257304508090357354422452528361859501960174099402939373094654246403170102285365506277376=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P127
