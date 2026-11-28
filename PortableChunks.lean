-- SPDX-License-Identifier: Apache-2.0
import GridReader

namespace LonelyRunner.Seven.CoverTree

/-- All arithmetic contracts concerning one full residue, across the four lift levels. -/
structure FactsAt (p : ℕ) (row : Row) (pool : List ℕ) (r : Point p) : Prop where
  mask : ∀ i ≤ 3, ∀ a : Fin (4*p+1),
    (row (2^i*p) (r.val%(2^i*p))).testBit a.val = true → Good p a.val r.val
  scale : ¬p ∣ r.val → 8 ∣ r.val → ∃ c : Point p,
    c.val%2 = 1 ∧ ¬p ∣ c.val ∧ c.val*r.val%(8*p) = 8
  domain : ¬p ∣ r.val → (orient p r).val%p ∈ pool
  parity : (orient p r).val%2 = r.val%2
  undo : ∀ a : Fin (4*p+1), Good p a.val (orient p r).val → Good p a.val r.val

/-- Padding the final block by modular wraparound also covers partial last blocks. -/
def blockPoint (N B : ℕ) (hN : 0 < N) (b : ℕ) (k : Fin B) : Fin N :=
  ⟨(b*B+k.val)%N,Nat.mod_lt _ hN⟩

theorem forall_of_blocks {N B blocks : ℕ} (hN : 0 < N) (hB : 0 < B)
    (enough : N ≤ blocks*B) (P : Fin N → Prop)
    (h : ∀ b : Fin blocks, ∀ k : Fin B, P (blockPoint N B hN b.val k)) : ∀ r, P r := by
  intro r
  have lt : r.val / B < blocks := (Nat.div_lt_iff_lt_mul hB).mpr (r.isLt.trans_le enough)
  let b : Fin blocks := ⟨r.val/B,lt⟩
  let k : Fin B := ⟨r.val%B,Nat.mod_lt _ hB⟩
  have eq : blockPoint N B hN b.val k = r := by
    apply Fin.ext
    change (r.val/B*B + r.val%B)%N = r.val
    rw [Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
  exact eq ▸ h b k

/-- Turn independently checked bounded row blocks and the existing cover certificate into
the exact grid obligation expected by the seven-speed reduction. -/
theorem gridCloses_of_row_blocks (prime : Nat.Prime p) (hp : 8 < 8*p)
    (row : Row) (pool : List ℕ) (B blocks : ℕ) (hB : 0 < B) (enough : 8*p ≤ blocks*B)
    (facts : ∀ b : Fin blocks, ∀ k : Fin B,
      FactsAt p row pool (blockPoint (8*p) B (by omega) b.val k))
    (early : ℕ) (checked : cover p row (layers p row 3 p) 6 pool [] (anchor p row &&& early) = true) :
    GridCloses p := by
  have allFacts := forall_of_blocks (by omega : 0 < 8*p) hB enough (FactsAt p row pool) facts
  exact gridCloses_of_cover prime hp row (fun i hi r => (allFacts r).mask i hi) pool
    ⟨fun r => (allFacts r).scale, fun r => (allFacts r).domain,
     fun r => (allFacts r).parity, fun r => (allFacts r).undo⟩ early checked

#print axioms gridCloses_of_row_blocks
end LonelyRunner.Seven.CoverTree
