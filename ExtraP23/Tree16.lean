-- SPDX-License-Identifier: Apache-2.0
import ExtraP23.Data

namespace LonelyRunner.Seven.ExtraP23
open CoverTree Extra
set_option maxHeartbeats 0
set_option maxRecDepth 65536
set_option exponentiation.threshold 2048

theorem root16 : cover 23 mask (Extra.layers 46 16 mask 4 23) 6 pool []
    (Extra.anchor 46 16 mask &&& early) = true := by decide

end LonelyRunner.Seven.ExtraP23
