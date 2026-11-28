-- SPDX-License-Identifier: Apache-2.0
import C1.P113.Data
import C1.Arithmetic
namespace LonelyRunner.Seven.Fast.P113
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem word4 : ∀ r : Fin 64, let x:=(256+r.val)%904; mask 904 x=word 113 x 453 := by decide +kernel
theorem word5 : ∀ r : Fin 64, let x:=(320+r.val)%904; mask 904 x=word 113 x 453 := by decide +kernel
theorem word6 : ∀ r : Fin 64, let x:=(384+r.val)%904; mask 904 x=word 113 x 453 := by decide +kernel
theorem word7 : ∀ r : Fin 64, let x:=(448+r.val)%904; mask 904 x=word 113 x 453 := by decide +kernel

end LonelyRunner.Seven.Fast.P113
