-- SPDX-License-Identifier: Apache-2.0
import Campaign.P59.Row000
import Campaign.P59.Row001
import Campaign.P59.Row002
import Campaign.P59.Row003
import Campaign.P59.Row004
import Campaign.P59.Row005
import Campaign.P59.Row006
import Campaign.P59.Row007
import Campaign.P59.Row008
import Campaign.P59.Row009
import Campaign.P59.Row010
import Campaign.P59.Row011
import Campaign.P59.Row012
import Campaign.P59.Row013
import Campaign.P59.Row014

namespace LonelyRunner.Seven.Production.P59
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem allRows (b : Fin 15) (k : Fin 32) : FactsAt 59 mask pool (blockPoint 472 32 (by decide) b.val k) := by
  obtain ⟨b,hb⟩ := b
  interval_cases b
  · exact block0 k
  · exact block1 k
  · exact block2 k
  · exact block3 k
  · exact block4 k
  · exact block5 k
  · exact block6 k
  · exact block7 k
  · exact block8 k
  · exact block9 k
  · exact block10 k
  · exact block11 k
  · exact block12 k
  · exact block13 k
  · exact block14 k

end LonelyRunner.Seven.Production.P59
