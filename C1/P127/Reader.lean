-- SPDX-License-Identifier: Apache-2.0
import C1.P127.Word000
import C1.P127.Word004
import C1.P127.Word008
import C1.P127.Word012
namespace LonelyRunner.Seven.Fast.P127
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem row_words (r : Point 127) : mask 1016 r.val = word 127 r.val 509 := by
  let k : Fin 64 := ⟨r.val%64,Nat.mod_lt _ (by decide)⟩
  have hd : r.val/64 < 16 := by have := r.isLt; change r.val < 1016 at this; omega
  have point : (r.val/64*64+k.val)%1016=r.val := by simp only [k,Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
  generalize hn : r.val/64=n at hd point
  interval_cases n
  · simpa only [show 0*64=0 from rfl,point] using word0 k
  · simpa only [show 1*64=64 from rfl,point] using word1 k
  · simpa only [show 2*64=128 from rfl,point] using word2 k
  · simpa only [show 3*64=192 from rfl,point] using word3 k
  · simpa only [show 4*64=256 from rfl,point] using word4 k
  · simpa only [show 5*64=320 from rfl,point] using word5 k
  · simpa only [show 6*64=384 from rfl,point] using word6 k
  · simpa only [show 7*64=448 from rfl,point] using word7 k
  · simpa only [show 8*64=512 from rfl,point] using word8 k
  · simpa only [show 9*64=576 from rfl,point] using word9 k
  · simpa only [show 10*64=640 from rfl,point] using word10 k
  · simpa only [show 11*64=704 from rfl,point] using word11 k
  · simpa only [show 12*64=768 from rfl,point] using word12 k
  · simpa only [show 13*64=832 from rfl,point] using word13 k
  · simpa only [show 14*64=896 from rfl,point] using word14 k
  · simpa only [show 15*64=960 from rfl,point] using word15 k

def factor (x : Nat) := (if Nat.ble x 62 then (if Nat.ble x 30 then (if Nat.ble x 14 then (if Nat.ble x 6 then (if Nat.ble x 2 then (if Nat.ble x 0 then (nat_lit 0x0) else (if Nat.ble x 1 then (nat_lit 0x1) else (nat_lit 0xbf))) else (if Nat.ble x 4 then (if Nat.ble x 3 then (nat_lit 0x55) else (nat_lit 0x9f)) else (if Nat.ble x 5 then (nat_lit 0x33) else (nat_lit 0xe9)))) else (if Nat.ble x 10 then (if Nat.ble x 8 then (if Nat.ble x 7 then (nat_lit 0x6d) else (nat_lit 0x8f)) else (if Nat.ble x 9 then (nat_lit 0x71) else (nat_lit 0x59))) else (if Nat.ble x 12 then (if Nat.ble x 11 then (nat_lit 0xe7) else (nat_lit 0x35)) else (if Nat.ble x 13 then (nat_lit 0xd7) else (nat_lit 0xf5))))) else (if Nat.ble x 22 then (if Nat.ble x 18 then (if Nat.ble x 16 then (if Nat.ble x 15 then (nat_lit 0x11) else (nat_lit 0x87)) else (if Nat.ble x 17 then (nat_lit 0xf) else (nat_lit 0xf7))) else (if Nat.ble x 20 then (if Nat.ble x 19 then (nat_lit 0x6b) else (nat_lit 0xeb)) else (if Nat.ble x 21 then (nat_lit 0x79) else (nat_lit 0xb3)))) else (if Nat.ble x 26 then (if Nat.ble x 24 then (if Nat.ble x 23 then (nat_lit 0xf3) else (nat_lit 0xd9)) else (if Nat.ble x 25 then (nat_lit 0x3d) else (nat_lit 0xab))) else (if Nat.ble x 28 then (if Nat.ble x 27 then (nat_lit 0xcf) else (nat_lit 0x3b)) else (if Nat.ble x 29 then (nat_lit 0xdb) else (nat_lit 0xc7)))))) else (if Nat.ble x 46 then (if Nat.ble x 38 then (if Nat.ble x 34 then (if Nat.ble x 32 then (if Nat.ble x 31 then (nat_lit 0x29) else (nat_lit 0x83)) else (if Nat.ble x 33 then (nat_lit 0x4d) else (nat_lit 0x47))) else (if Nat.ble x 36 then (if Nat.ble x 35 then (nat_lit 0xe1) else (nat_lit 0xbb)) else (if Nat.ble x 37 then (nat_lit 0x67) else (nat_lit 0x75)))) else (if Nat.ble x 42 then (if Nat.ble x 40 then (if Nat.ble x 39 then (nat_lit 0xf1) else (nat_lit 0xb5)) else (if Nat.ble x 41 then (nat_lit 0x1f) else (nat_lit 0xfb))) else (if Nat.ble x 44 then (if Nat.ble x 43 then (nat_lit 0x41) else (nat_lit 0x99)) else (if Nat.ble x 45 then (nat_lit 0xaf) else (nat_lit 0xb9))))) else (if Nat.ble x 54 then (if Nat.ble x 50 then (if Nat.ble x 48 then (if Nat.ble x 47 then (nat_lit 0xe3) else (nat_lit 0x2d)) else (if Nat.ble x 49 then (nat_lit 0xc5) else (nat_lit 0xdd))) else (if Nat.ble x 52 then (if Nat.ble x 51 then (nat_lit 0x5) else (nat_lit 0x95)) else (if Nat.ble x 53 then (nat_lit 0x8b) else (nat_lit 0xa7)))) else (if Nat.ble x 58 then (if Nat.ble x 56 then (if Nat.ble x 55 then (nat_lit 0x61) else (nat_lit 0x5d)) else (if Nat.ble x 57 then (nat_lit 0xcd) else (nat_lit 0xad))) else (if Nat.ble x 60 then (if Nat.ble x 59 then (nat_lit 0x9b) else (nat_lit 0xa3)) else (if Nat.ble x 61 then (nat_lit 0x19) else (nat_lit 0xd3))))))) else (if Nat.ble x 94 then (if Nat.ble x 78 then (if Nat.ble x 70 then (if Nat.ble x 66 then (if Nat.ble x 64 then (if Nat.ble x 63 then (nat_lit 0x7d) else (nat_lit 0x81)) else (if Nat.ble x 65 then (nat_lit 0x2b) else (nat_lit 0xe5))) else (if Nat.ble x 68 then (if Nat.ble x 67 then (nat_lit 0x5b) else (nat_lit 0x63)) else (if Nat.ble x 69 then (nat_lit 0x51) else (nat_lit 0x31)))) else (if Nat.ble x 74 then (if Nat.ble x 72 then (if Nat.ble x 71 then (nat_lit 0xa1) else (nat_lit 0x9d)) else (if Nat.ble x 73 then (nat_lit 0x57) else (nat_lit 0x73))) else (if Nat.ble x 76 then (if Nat.ble x 75 then (nat_lit 0x69) else (nat_lit 0xf9)) else (if Nat.ble x 77 then (nat_lit 0x21) else (nat_lit 0x39))))) else (if Nat.ble x 86 then (if Nat.ble x 82 then (if Nat.ble x 80 then (if Nat.ble x 79 then (nat_lit 0xd1) else (nat_lit 0x1b)) else (if Nat.ble x 81 then (nat_lit 0x45) else (nat_lit 0x4f))) else (if Nat.ble x 84 then (if Nat.ble x 83 then (nat_lit 0x65) else (nat_lit 0xbd)) else (if Nat.ble x 85 then (nat_lit 0x3) else (nat_lit 0xdf)))) else (if Nat.ble x 90 then (if Nat.ble x 88 then (if Nat.ble x 87 then (nat_lit 0x49) else (nat_lit 0xd)) else (if Nat.ble x 89 then (nat_lit 0x89) else (nat_lit 0x97))) else (if Nat.ble x 92 then (if Nat.ble x 91 then (nat_lit 0x43) else (nat_lit 0x1d)) else (if Nat.ble x 93 then (nat_lit 0xb7) else (nat_lit 0xb1)))))) else (if Nat.ble x 110 then (if Nat.ble x 102 then (if Nat.ble x 98 then (if Nat.ble x 96 then (if Nat.ble x 95 then (nat_lit 0x7b) else (nat_lit 0xd5)) else (if Nat.ble x 97 then (nat_lit 0x37) else (nat_lit 0x23))) else (if Nat.ble x 100 then (if Nat.ble x 99 then (nat_lit 0xc3) else (nat_lit 0x2f)) else (if Nat.ble x 101 then (nat_lit 0x53) else (nat_lit 0xc1)))) else (if Nat.ble x 106 then (if Nat.ble x 104 then (if Nat.ble x 103 then (nat_lit 0x25) else (nat_lit 0xb)) else (if Nat.ble x 105 then (nat_lit 0x4b) else (nat_lit 0x85))) else (if Nat.ble x 108 then (if Nat.ble x 107 then (nat_lit 0x13) else (nat_lit 0x93)) else (if Nat.ble x 109 then (nat_lit 0x7) else (nat_lit 0xef))))) else (if Nat.ble x 118 then (if Nat.ble x 114 then (if Nat.ble x 112 then (if Nat.ble x 111 then (nat_lit 0x77) else (nat_lit 0xed)) else (if Nat.ble x 113 then (nat_lit 0x9) else (nat_lit 0x27))) else (if Nat.ble x 116 then (if Nat.ble x 115 then (nat_lit 0xc9) else (nat_lit 0x17)) else (if Nat.ble x 117 then (nat_lit 0xa5) else (nat_lit 0x8d)))) else (if Nat.ble x 122 then (if Nat.ble x 120 then (if Nat.ble x 119 then (nat_lit 0x6f) else (nat_lit 0x91)) else (if Nat.ble x 121 then (nat_lit 0x15) else (nat_lit 0xcb))) else (if Nat.ble x 124 then (if Nat.ble x 123 then (nat_lit 0x5f) else (nat_lit 0xa9)) else (if Nat.ble x 125 then (nat_lit 0x3f) else (nat_lit 0xfd))))))))
theorem reader : ReadOK 127 pool := by
  constructor
  · have valid : ∀ r : Point 127, ¬127 ∣ r.val → 8 ∣ r.val →
        let c := factor (r.val/8)
        c<1016 ∧ c%2=1 ∧ ¬127 ∣ c ∧ c*r.val%1016=8 := by decide +kernel
    intro r hr h8
    obtain ⟨lt,odd,np,mul⟩ := valid r hr h8
    exact ⟨⟨_,lt⟩,odd,np,mul⟩
  · decide +kernel
  · decide +kernel
  · exact undoGood

theorem rows : ∀ i ≤ 3, CoverTree.RowOK 127 mask (2^i*127) := by
  have h3 : CoverTree.RowOK 127 mask 1016 := finalRows mask row_words
  have h2 : CoverTree.RowOK 127 mask 508 := halfRows (by decide) mask (by decide +kernel) h3
  have h1 : CoverTree.RowOK 127 mask 254 := halfRows (by decide) mask (by decide +kernel) h2
  have h0 : CoverTree.RowOK 127 mask 127 := halfRows (by decide) mask (by decide +kernel) h1
  intro i hi
  interval_cases i <;> assumption

end LonelyRunner.Seven.Fast.P127
