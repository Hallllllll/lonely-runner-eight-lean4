-- SPDX-License-Identifier: Apache-2.0
import ExtraP29.Data

namespace LonelyRunner.Seven.ExtraP29
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root16 : cover 29 mask (Extra.layers 58 16 mask 4 29) 6 pool []
    (Extra.anchor 58 16 mask &&& early) = true := by decide

end LonelyRunner.Seven.ExtraP29
