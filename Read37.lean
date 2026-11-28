-- SPDX-License-Identifier: Apache-2.0
import GridReader

namespace LonelyRunner.Seven.Pilot37
open CoverTree

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem reader37 : ReadOK 37 (List.range' 1 18) := by
  constructor
  · decide
  · decide
  · decide
  · unfold Good
    decide

end LonelyRunner.Seven.Pilot37
