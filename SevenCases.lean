-- SPDX-License-Identifier: Apache-2.0
import SevenTables

namespace LonelyRunner.Seven

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem prefix1 : sortedCheck 6 1 (fun xs => gridCheck rows (1::xs)) = true := by decide

theorem prefix2 : sortedCheck 6 2 (fun xs => gridCheck rows (2::xs)) = true := by decide

theorem prefix3 : sortedCheck 6 3 (fun xs => gridCheck rows (3::xs)) = true := by decide

theorem prefix4 : sortedCheck 6 4 (fun xs => gridCheck rows (4::xs)) = true := by decide

theorem prefix5 : sortedCheck 6 5 (fun xs => gridCheck rows (5::xs)) = true := by decide

theorem prefix6 : sortedCheck 6 6 (fun xs => gridCheck rows (6::xs)) = true := by decide

theorem prefix7 : sortedCheck 6 7 (fun xs => gridCheck rows (7::xs)) = true := by decide

theorem prefix8 : sortedCheck 6 8 (fun xs => gridCheck rows (8::xs)) = true := by decide

theorem prefix9 : sortedCheck 6 9 (fun xs => gridCheck rows (9::xs)) = true := by decide

theorem prefix10 : sortedCheck 6 10 (fun xs => gridCheck rows (10::xs)) = true := by decide

theorem prefix11 : sortedCheck 6 11 (fun xs => gridCheck rows (11::xs)) = true := by decide

theorem prefix12 : sortedCheck 6 12 (fun xs => gridCheck rows (12::xs)) = true := by decide

theorem prefix13 : sortedCheck 6 13 (fun xs => gridCheck rows (13::xs)) = true := by decide

theorem prefix14 : sortedCheck 6 14 (fun xs => gridCheck rows (14::xs)) = true := by decide

theorem prefix15 : sortedCheck 6 15 (fun xs => gridCheck rows (15::xs)) = true := by decide

end LonelyRunner.Seven
