-- SPDX-License-Identifier: Apache-2.0
import GridReader

namespace LonelyRunner.Seven.Pilot43
open CoverTree

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem reader43 : ReadOK 43 (List.range' 1 21) := by
  constructor
  · decide
  · decide
  · decide
  · unfold Good
    decide

end LonelyRunner.Seven.Pilot43
