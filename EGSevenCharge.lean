import EGCharge
import SixBase

namespace LonelyRunner.EightGeometry
open UnrestrictedBase
/-- The exact charge used by the seven-speed row checker. -/
def charge8 (q x : Nat) : Nat :=
  let g := x.gcd q
  if g=q then 0 else g*((q/g+3)/4)

theorem charge8_mod {q d : Nat} (h : q∣d) (x : Nat) : charge8 q (x%d)=charge8 q x := by
  have eq : (x%d).gcd q=x.gcd q := by
    exact Nat.ModEq.gcd_eq (show x%d ≡ x [MOD q] from Nat.mod_mod_of_dvd _ h)
  simp only [charge8,eq]

/-- The starting time for the fixed coordinates comes from the checked
six-speed case after omitting any exceptional coordinate. -/
theorem seven_charge_repair {q : Nat} (hq : 0<q) (v : Fin 7→Nat) (hv : ∀ i,0<v i)
    (exception : ∃ j,¬q∣v j) (budget : ∑ i,charge8 q (v i)<q) :
    ∃ t : ℝ,∀ i,1/8≤Gap (t*v i) := by
  obtain ⟨j,hj⟩ := exception
  obtain ⟨t,h⟩ := holds_six (fun i => v (j.succAbove i)) (fun i => hv _)
  have fixed i (hi : q∣v i) : 1/(8:ℝ)≤Gap (t*v i) := by
    have ne : i≠j := by rintro rfl; exact hj hi
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne
    exact (by norm_num : (1:ℝ)/8 ≤ 1/((6:ℝ)+1)).trans (h k)
  obtain ⟨a,ha⟩ := cyclic_repair hq (by decide : 0<8) (fun s => (s+3)/4)
    (fun s _ _ => by omega) v t fixed budget
  exact ⟨_,ha⟩

/-- Direct import for a checker using reduced entries at a multiple of q. -/
theorem seven_charge_of_row {q d : Nat} (hq : 0<q) (div : q∣d)
    (v : Fin 7→Nat) (hv : ∀ i,0<v i) (exception : ∃ j,¬q∣v j)
    (budget : ∑ i,charge8 q (v i%d)<q) : ∃ t : ℝ,∀ i,1/8≤Gap (t*v i) :=
  seven_charge_repair hq v hv exception (by simpa only [charge8_mod div] using budget)

#print axioms seven_charge_repair
#print axioms seven_charge_of_row
end LonelyRunner.EightGeometry
