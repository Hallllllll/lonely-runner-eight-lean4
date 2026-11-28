-- SPDX-License-Identifier: Apache-2.0
import C1.P103.Data
import C1.Arithmetic
namespace LonelyRunner.Seven.Fast.P103
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem word8 : ∀ r : Fin 64, let x:=(512+r.val)%824; mask 824 x=word 103 x 413 := by decide +kernel
theorem word9 : ∀ r : Fin 64, let x:=(576+r.val)%824; mask 824 x=word 103 x 413 := by decide +kernel
theorem word10 : ∀ r : Fin 64, let x:=(640+r.val)%824; mask 824 x=word 103 x 413 := by decide +kernel
theorem word11 : ∀ r : Fin 64, let x:=(704+r.val)%824; mask 824 x=word 103 x 413 := by decide +kernel

end LonelyRunner.Seven.Fast.P103
