-- SPDX-License-Identifier: Apache-2.0
import Campaign.P67.Row000
import Campaign.P67.Row001
import Campaign.P67.Row002
import Campaign.P67.Row003
import Campaign.P67.Row004
import Campaign.P67.Row005
import Campaign.P67.Row006
import Campaign.P67.Row007
import Campaign.P67.Row008
import Campaign.P67.Row009
import Campaign.P67.Row010
import Campaign.P67.Row011
import Campaign.P67.Row012
import Campaign.P67.Row013
import Campaign.P67.Row014
import Campaign.P67.Row015
import Campaign.P67.Row016

namespace LonelyRunner.Seven.Production.P67
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem allRows (b : Fin 17) (k : Fin 32) : FactsAt 67 mask pool (blockPoint 536 32 (by decide) b.val k) := by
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

end LonelyRunner.Seven.Production.P67
