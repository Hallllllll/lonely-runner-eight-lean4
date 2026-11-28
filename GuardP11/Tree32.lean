-- SPDX-License-Identifier: Apache-2.0
import GuardP11.Data

namespace LonelyRunner.Seven.GuardP11
open CoverTree Guarded
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root32 : cover 11 mask (Guarded.layers 44 32 mask 5 11) 6 pool []
    (Extra.anchor 44 32 mask &&& early) = true := by decide

end LonelyRunner.Seven.GuardP11
