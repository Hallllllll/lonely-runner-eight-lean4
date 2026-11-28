-- SPDX-License-Identifier: Apache-2.0
import C1.P89.CubeData
import C1.Tree
namespace LonelyRunner.Seven.Fast.P89
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem branch4 : cover 89 mask (layers 89 mask 3 89) 5 [1,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44] [4] 548957044651422593008515161183874250113431310530593717363581286522924300519774285603954436899602432=true := by
  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))
  decide +kernel

end LonelyRunner.Seven.Fast.P89
