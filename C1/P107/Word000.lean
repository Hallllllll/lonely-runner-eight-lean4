-- SPDX-License-Identifier: Apache-2.0
import C1.P107.Data
import C1.Arithmetic
namespace LonelyRunner.Seven.Fast.P107
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem word0 : ∀ r : Fin 64, let x:=(0+r.val)%856; mask 856 x=word 107 x 429 := by decide +kernel
theorem word1 : ∀ r : Fin 64, let x:=(64+r.val)%856; mask 856 x=word 107 x 429 := by decide +kernel
theorem word2 : ∀ r : Fin 64, let x:=(128+r.val)%856; mask 856 x=word 107 x 429 := by decide +kernel
theorem word3 : ∀ r : Fin 64, let x:=(192+r.val)%856; mask 856 x=word 107 x 429 := by decide +kernel

end LonelyRunner.Seven.Fast.P107
