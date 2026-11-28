-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Data

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem node21 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31,32,33] [21] 454079722713303737823726478702341253629070372437470804172148049991163772928 = true := by
  decide

theorem node23 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,24,25,26,27,28,29,30,31,32,33] [23] 454079722713303737799302331025500140719808076419677336573428462130600935424 = true := by
  decide

theorem node25 : cover 67 mask (layers 67 mask 3 67) 5 [1,3,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,24,25,26,27,28,29,30,31,32,33] [25] 454086624354338230441950772344908857188710384991178476021624188345681772544 = true := by
  decide

end LonelyRunner.Seven.Production.P67
