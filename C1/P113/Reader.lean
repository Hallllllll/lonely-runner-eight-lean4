-- SPDX-License-Identifier: Apache-2.0
import C1.P113.Word000
import C1.P113.Word004
import C1.P113.Word008
import C1.P113.Word012
namespace LonelyRunner.Seven.Fast.P113
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem row_words (r : Point 113) : mask 904 r.val = word 113 r.val 453 := by
  let k : Fin 64 := ⟨r.val%64,Nat.mod_lt _ (by decide)⟩
  have hd : r.val/64 < 15 := by have := r.isLt; change r.val < 904 at this; omega
  have point : (r.val/64*64+k.val)%904=r.val := by simp only [k,Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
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

def factor (x : Nat) := (if Nat.ble x 55 then (if Nat.ble x 27 then (if Nat.ble x 13 then (if Nat.ble x 6 then (if Nat.ble x 2 then (if Nat.ble x 0 then (nat_lit 0x0) else (if Nat.ble x 1 then (nat_lit 0x1) else (nat_lit 0x39))) else (if Nat.ble x 4 then (if Nat.ble x 3 then (nat_lit 0x97) else (nat_lit 0x55)) else (if Nat.ble x 5 then (nat_lit 0xb5) else (nat_lit 0x13)))) else (if Nat.ble x 9 then (if Nat.ble x 7 then (nat_lit 0x61) else (if Nat.ble x 8 then (nat_lit 0x63) else (nat_lit 0xc9))) else (if Nat.ble x 11 then (if Nat.ble x 10 then (nat_lit 0x93) else (nat_lit 0xb9)) else (if Nat.ble x 12 then (nat_lit 0xb3) else (nat_lit 0x57))))) else (if Nat.ble x 20 then (if Nat.ble x 16 then (if Nat.ble x 14 then (nat_lit 0x69) else (if Nat.ble x 15 then (nat_lit 0xd3) else (nat_lit 0xdb))) else (if Nat.ble x 18 then (if Nat.ble x 17 then (nat_lit 0x85) else (nat_lit 0x9d)) else (if Nat.ble x 19 then (nat_lit 0x77) else (nat_lit 0x11)))) else (if Nat.ble x 23 then (if Nat.ble x 21 then (nat_lit 0xb7) else (if Nat.ble x 22 then (nat_lit 0x95) else (nat_lit 0x3b))) else (if Nat.ble x 25 then (if Nat.ble x 24 then (nat_lit 0x21) else (nat_lit 0xd9)) else (if Nat.ble x 26 then (nat_lit 0xd5) else (nat_lit 0x43)))))) else (if Nat.ble x 41 then (if Nat.ble x 34 then (if Nat.ble x 30 then (if Nat.ble x 28 then (nat_lit 0x6d) else (if Nat.ble x 29 then (nat_lit 0x27) else (nat_lit 0x31))) else (if Nat.ble x 32 then (if Nat.ble x 31 then (nat_lit 0xaf) else (nat_lit 0x35)) else (if Nat.ble x 33 then (nat_lit 0x89) else (nat_lit 0x7b)))) else (if Nat.ble x 37 then (if Nat.ble x 35 then (nat_lit 0x9b) else (if Nat.ble x 36 then (nat_lit 0x87) else (nat_lit 0x37))) else (if Nat.ble x 39 then (if Nat.ble x 38 then (nat_lit 0x3) else (nat_lit 0x1d)) else (if Nat.ble x 40 then (nat_lit 0x41) else (nat_lit 0xd7))))) else (if Nat.ble x 48 then (if Nat.ble x 44 then (if Nat.ble x 42 then (nat_lit 0x23) else (if Nat.ble x 43 then (nat_lit 0xcd) else (nat_lit 0x83))) else (if Nat.ble x 46 then (if Nat.ble x 45 then (nat_lit 0xdd) else (nat_lit 0xc7)) else (if Nat.ble x 47 then (nat_lit 0x65) else (nat_lit 0x49)))) else (if Nat.ble x 51 then (if Nat.ble x 49 then (nat_lit 0x8f) else (if Nat.ble x 50 then (nat_lit 0xa5) else (nat_lit 0xc3))) else (if Nat.ble x 53 then (if Nat.ble x 52 then (nat_lit 0xa3) else (nat_lit 0x91)) else (if Nat.ble x 54 then (nat_lit 0xcb) else (nat_lit 0x25))))))) else (if Nat.ble x 83 then (if Nat.ble x 69 then (if Nat.ble x 62 then (if Nat.ble x 58 then (if Nat.ble x 56 then (nat_lit 0x6f) else (if Nat.ble x 57 then (nat_lit 0x73) else (nat_lit 0xbd))) else (if Nat.ble x 60 then (if Nat.ble x 59 then (nat_lit 0x17) else (nat_lit 0x51)) else (if Nat.ble x 61 then (nat_lit 0x3f) else (nat_lit 0x1f)))) else (if Nat.ble x 65 then (if Nat.ble x 63 then (nat_lit 0x3d) else (if Nat.ble x 64 then (nat_lit 0x53) else (nat_lit 0x99))) else (if Nat.ble x 67 then (if Nat.ble x 66 then (nat_lit 0x7d) else (nat_lit 0x1b)) else (if Nat.ble x 68 then (nat_lit 0x5) else (nat_lit 0x5f))))) else (if Nat.ble x 76 then (if Nat.ble x 72 then (if Nat.ble x 70 then (nat_lit 0x15) else (if Nat.ble x 71 then (nat_lit 0xbf) else (nat_lit 0xb))) else (if Nat.ble x 74 then (if Nat.ble x 73 then (nat_lit 0xa1) else (nat_lit 0xc5)) else (if Nat.ble x 75 then (nat_lit 0xdf) else (nat_lit 0xab)))) else (if Nat.ble x 79 then (if Nat.ble x 77 then (nat_lit 0x5b) else (if Nat.ble x 78 then (nat_lit 0x47) else (nat_lit 0x67))) else (if Nat.ble x 81 then (if Nat.ble x 80 then (nat_lit 0x59) else (nat_lit 0xad)) else (if Nat.ble x 82 then (nat_lit 0x33) else (nat_lit 0xb1)))))) else (if Nat.ble x 97 then (if Nat.ble x 90 then (if Nat.ble x 86 then (if Nat.ble x 84 then (nat_lit 0xbb) else (if Nat.ble x 85 then (nat_lit 0x75) else (nat_lit 0x9f))) else (if Nat.ble x 88 then (if Nat.ble x 87 then (nat_lit 0xd) else (nat_lit 0x9)) else (if Nat.ble x 89 then (nat_lit 0xc1) else (nat_lit 0xa7)))) else (if Nat.ble x 93 then (if Nat.ble x 91 then (nat_lit 0x4d) else (if Nat.ble x 92 then (nat_lit 0x2b) else (nat_lit 0xd1))) else (if Nat.ble x 95 then (if Nat.ble x 94 then (nat_lit 0x6b) else (nat_lit 0x45)) else (if Nat.ble x 96 then (nat_lit 0x5d) else (nat_lit 0x7))))) else (if Nat.ble x 104 then (if Nat.ble x 100 then (if Nat.ble x 98 then (nat_lit 0xf) else (if Nat.ble x 99 then (nat_lit 0x79) else (nat_lit 0x8b))) else (if Nat.ble x 102 then (if Nat.ble x 101 then (nat_lit 0x2f) else (nat_lit 0x29)) else (if Nat.ble x 103 then (nat_lit 0x4f) else (nat_lit 0x19)))) else (if Nat.ble x 108 then (if Nat.ble x 106 then (if Nat.ble x 105 then (nat_lit 0x7f) else (nat_lit 0x81)) else (if Nat.ble x 107 then (nat_lit 0xcf) else (nat_lit 0x2d))) else (if Nat.ble x 110 then (if Nat.ble x 109 then (nat_lit 0x8d) else (nat_lit 0x4b)) else (if Nat.ble x 111 then (nat_lit 0xa9) else (nat_lit 0xe1))))))))
theorem reader : ReadOK 113 pool := by
  constructor
  · have valid : ∀ r : Point 113, ¬113 ∣ r.val → 8 ∣ r.val →
        let c := factor (r.val/8)
        c<904 ∧ c%2=1 ∧ ¬113 ∣ c ∧ c*r.val%904=8 := by decide +kernel
    intro r hr h8
    obtain ⟨lt,odd,np,mul⟩ := valid r hr h8
    exact ⟨⟨_,lt⟩,odd,np,mul⟩
  · decide +kernel
  · decide +kernel
  · exact undoGood

theorem rows : ∀ i ≤ 3, CoverTree.RowOK 113 mask (2^i*113) := by
  have h3 : CoverTree.RowOK 113 mask 904 := finalRows mask row_words
  have h2 : CoverTree.RowOK 113 mask 452 := halfRows (by decide) mask (by decide +kernel) h3
  have h1 : CoverTree.RowOK 113 mask 226 := halfRows (by decide) mask (by decide +kernel) h2
  have h0 : CoverTree.RowOK 113 mask 113 := halfRows (by decide) mask (by decide +kernel) h1
  intro i hi
  interval_cases i <;> assumption

end LonelyRunner.Seven.Fast.P113
