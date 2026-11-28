-- SPDX-License-Identifier: Apache-2.0
import GuardP19.Data

namespace LonelyRunner.Seven.GuardP19
open CoverTree Guarded
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root16 : cover 19 mask (Guarded.layers 38 16 mask 4 19) 6 pool []
    (Extra.anchor 38 16 mask &&& early) = true := by decide

end LonelyRunner.Seven.GuardP19
