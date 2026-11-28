-- SPDX-License-Identifier: Apache-2.0
import ExtraP41.Data

namespace LonelyRunner.Seven.ExtraP41
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root16 : cover 41 mask (Extra.layers 82 16 mask 4 41) 6 pool []
    (Extra.anchor 82 16 mask &&& early) = true := by decide

end LonelyRunner.Seven.ExtraP41
