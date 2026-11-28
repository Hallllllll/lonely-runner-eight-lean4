-- SPDX-License-Identifier: Apache-2.0
import Campaign.P73.Row000
import Campaign.P73.Row001
import Campaign.P73.Row002
import Campaign.P73.Row003
import Campaign.P73.Row004
import Campaign.P73.Row005
import Campaign.P73.Row006
import Campaign.P73.Row007
import Campaign.P73.Row008
import Campaign.P73.Row009
import Campaign.P73.Row010
import Campaign.P73.Row011
import Campaign.P73.Row012
import Campaign.P73.Row013
import Campaign.P73.Row014
import Campaign.P73.Row015
import Campaign.P73.Row016
import Campaign.P73.Row017
import Campaign.P73.Row018

namespace LonelyRunner.Seven.Production.P73
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem allRows (b : Fin 19) (k : Fin 32) : FactsAt 73 mask pool (blockPoint 584 32 (by decide) b.val k) := by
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
  · exact block15 k
  · exact block16 k
  · exact block17 k
  · exact block18 k

end LonelyRunner.Seven.Production.P73
