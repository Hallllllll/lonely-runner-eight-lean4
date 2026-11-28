-- SPDX-License-Identifier: Apache-2.0
import C1.P89.Word000
import C1.P89.Word004
import C1.P89.Word008
namespace LonelyRunner.Seven.Fast.P89
open CoverTree
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option exponentiation.threshold 1000000
theorem row_words (r : Point 89) : mask 712 r.val = word 89 r.val 357 := by
  let k : Fin 64 := ⟨r.val%64,Nat.mod_lt _ (by decide)⟩
  have hd : r.val/64 < 12 := by have := r.isLt; change r.val < 712 at this; omega
  have point : (r.val/64*64+k.val)%712=r.val := by simp only [k,Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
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

def factor (x : Nat) := (if Nat.ble x 43 then (if Nat.ble x 21 then (if Nat.ble x 10 then (if Nat.ble x 4 then (if Nat.ble x 1 then (if Nat.ble x 0 then (nat_lit 0x0) else (nat_lit 0x1)) else (if Nat.ble x 2 then (nat_lit 0x2d) else (if Nat.ble x 3 then (nat_lit 0x77) else (nat_lit 0x43)))) else (if Nat.ble x 7 then (if Nat.ble x 5 then (nat_lit 0x6b) else (if Nat.ble x 6 then (nat_lit 0xf) else (nat_lit 0x33))) else (if Nat.ble x 8 then (nat_lit 0xa7) else (if Nat.ble x 9 then (nat_lit 0x63) else (nat_lit 0x9))))) else (if Nat.ble x 15 then (if Nat.ble x 12 then (if Nat.ble x 11 then (nat_lit 0x51) else (nat_lit 0x8d)) else (if Nat.ble x 13 then (nat_lit 0x89) else (if Nat.ble x 14 then (nat_lit 0x9f) else (nat_lit 0x5f)))) else (if Nat.ble x 18 then (if Nat.ble x 16 then (nat_lit 0x27) else (if Nat.ble x 17 then (nat_lit 0x15) else (nat_lit 0x5))) else (if Nat.ble x 19 then (nat_lit 0x4b) else (if Nat.ble x 20 then (nat_lit 0x31) else (nat_lit 0x11)))))) else (if Nat.ble x 32 then (if Nat.ble x 26 then (if Nat.ble x 23 then (if Nat.ble x 22 then (nat_lit 0x55) else (nat_lit 0x1f)) else (if Nat.ble x 24 then (nat_lit 0x73) else (if Nat.ble x 25 then (nat_lit 0x39) else (nat_lit 0x71)))) else (if Nat.ble x 29 then (if Nat.ble x 27 then (nat_lit 0x21) else (if Nat.ble x 28 then (nat_lit 0x23) else (nat_lit 0x2b))) else (if Nat.ble x 30 then (nat_lit 0x3) else (if Nat.ble x 31 then (nat_lit 0x17) else (nat_lit 0x99))))) else (if Nat.ble x 37 then (if Nat.ble x 34 then (if Nat.ble x 33 then (nat_lit 0x1b) else (nat_lit 0x37)) else (if Nat.ble x 35 then (nat_lit 0x75) else (if Nat.ble x 36 then (nat_lit 0x2f) else (nat_lit 0x4d)))) else (if Nat.ble x 40 then (if Nat.ble x 38 then (nat_lit 0xab) else (if Nat.ble x 39 then (nat_lit 0x69) else (nat_lit 0x45))) else (if Nat.ble x 41 then (nat_lit 0xa5) else (if Nat.ble x 42 then (nat_lit 0x35) else (nat_lit 0x1d))))))) else (if Nat.ble x 65 then (if Nat.ble x 54 then (if Nat.ble x 48 then (if Nat.ble x 45 then (if Nat.ble x 44 then (nat_lit 0x57) else (nat_lit 0x5b)) else (if Nat.ble x 46 then (nat_lit 0x95) else (if Nat.ble x 47 then (nat_lit 0x7d) else (nat_lit 0xd)))) else (if Nat.ble x 51 then (if Nat.ble x 49 then (nat_lit 0x6d) else (if Nat.ble x 50 then (nat_lit 0x49) else (nat_lit 0x7))) else (if Nat.ble x 52 then (nat_lit 0x65) else (if Nat.ble x 53 then (nat_lit 0x83) else (nat_lit 0x3d))))) else (if Nat.ble x 59 then (if Nat.ble x 56 then (if Nat.ble x 55 then (nat_lit 0x7b) else (nat_lit 0x97)) else (if Nat.ble x 57 then (nat_lit 0x19) else (if Nat.ble x 58 then (nat_lit 0x9b) else (nat_lit 0xaf)))) else (if Nat.ble x 62 then (if Nat.ble x 60 then (nat_lit 0x87) else (if Nat.ble x 61 then (nat_lit 0x8f) else (nat_lit 0x91))) else (if Nat.ble x 63 then (nat_lit 0x41) else (if Nat.ble x 64 then (nat_lit 0x79) else (nat_lit 0x3f)))))) else (if Nat.ble x 76 then (if Nat.ble x 70 then (if Nat.ble x 67 then (if Nat.ble x 66 then (nat_lit 0x93) else (nat_lit 0x5d)) else (if Nat.ble x 68 then (nat_lit 0xa1) else (if Nat.ble x 69 then (nat_lit 0x81) else (nat_lit 0x67)))) else (if Nat.ble x 73 then (if Nat.ble x 71 then (nat_lit 0xad) else (if Nat.ble x 72 then (nat_lit 0x9d) else (nat_lit 0x8b))) else (if Nat.ble x 74 then (nat_lit 0x53) else (if Nat.ble x 75 then (nat_lit 0x13) else (nat_lit 0x29))))) else (if Nat.ble x 82 then (if Nat.ble x 79 then (if Nat.ble x 77 then (nat_lit 0x25) else (if Nat.ble x 78 then (nat_lit 0x61) else (nat_lit 0xa9))) else (if Nat.ble x 80 then (nat_lit 0x4f) else (if Nat.ble x 81 then (nat_lit 0xb) else (nat_lit 0x7f)))) else (if Nat.ble x 85 then (if Nat.ble x 83 then (nat_lit 0xa3) else (if Nat.ble x 84 then (nat_lit 0x47) else (nat_lit 0x6f))) else (if Nat.ble x 86 then (nat_lit 0x3b) else (if Nat.ble x 87 then (nat_lit 0x85) else (nat_lit 0xb1))))))))
theorem reader : ReadOK 89 pool := by
  constructor
  · have valid : ∀ r : Point 89, ¬89 ∣ r.val → 8 ∣ r.val →
        let c := factor (r.val/8)
        c<712 ∧ c%2=1 ∧ ¬89 ∣ c ∧ c*r.val%712=8 := by decide +kernel
    intro r hr h8
    obtain ⟨lt,odd,np,mul⟩ := valid r hr h8
    exact ⟨⟨_,lt⟩,odd,np,mul⟩
  · decide +kernel
  · decide +kernel
  · exact undoGood

theorem rows : ∀ i ≤ 3, CoverTree.RowOK 89 mask (2^i*89) := by
  have h3 : CoverTree.RowOK 89 mask 712 := finalRows mask row_words
  have h2 : CoverTree.RowOK 89 mask 356 := halfRows (by decide) mask (by decide +kernel) h3
  have h1 : CoverTree.RowOK 89 mask 178 := halfRows (by decide) mask (by decide +kernel) h2
  have h0 : CoverTree.RowOK 89 mask 89 := halfRows (by decide) mask (by decide +kernel) h1
  intro i hi
  interval_cases i <;> assumption

end LonelyRunner.Seven.Fast.P89
