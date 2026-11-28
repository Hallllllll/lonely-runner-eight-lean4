-- SPDX-License-Identifier: Apache-2.0
import ExtraP13.Data

namespace LonelyRunner.Seven.ExtraP13
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root16 : cover 13 mask (Extra.layers 26 16 mask 4 13) 6 pool []
    (Extra.anchor 26 16 mask &&& early) = true := by decide

end LonelyRunner.Seven.ExtraP13
