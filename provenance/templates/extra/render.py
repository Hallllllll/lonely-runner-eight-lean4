"""Generate doubled-grid tree inputs and bounded arithmetic proofs."""
from pathlib import Path
import sys

def lookup(table, lo, hi):
    if hi - lo == 1:
        return f"(nat_lit {table[lo]})"
    mid = (lo + hi) // 2
    return f"(if x ≤ {mid-1} then {lookup(table, lo, mid)} else {lookup(table, mid, hi)})"

def emit(p):
    n = 16*p
    width = 16
    group = f"ExtraP{p}"
    dest = Path(group)
    dest.mkdir(exist_ok=True)
    def write(name, imports, body):
        (dest / (name + ".lean")).write_text(
            "-- SPDX-License-Identifier: Apache-2.0\n" + "".join(f"import {i}\n" for i in imports) +
            f"\nnamespace LonelyRunner.Seven.{group}\nopen CoverTree Extra\n" +
            "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\nset_option exponentiation.threshold 2048\n" +
            body + f"\nend LonelyRunner.Seven.{group}\n")
    ds = [p << i for i in range(5)]
    tables = {n: [sum(1 << a for a in range(1,n//2+1) if n <= 8*((a*x)%n) <= 7*n) for x in range(n)]}
    for d in reversed(ds[:-1]):
        tables[d] = [tables[2*d][x] & tables[2*d][x+d] for x in range(d)]
    data = ""
    for d in ds:
        data += f"\ndef at{d} (x : ℕ) : ℕ :=\n  {lookup(tables[d],0,d)}\n"
    data += "\ndef mask (d : ℕ) : ℕ → ℕ := " + "".join(f"if d = {d} then at{d} else " for d in ds[:-1]) + f"at{n}\n"
    pool = list(range(1, p//2+1))
    early = sum(1 << a for a in range(16,n//2+1,16))
    data += f"def pool : List ℕ := {pool}\ndef early : ℕ := {early}\n"
    inv = [next((c for c in range(1,n,2) if c%p and c*r%n in (8,16)),0) if r%p and r%8 == 0 else 0 for r in range(n)]
    data += f"def multiplier (x : ℕ) : ℕ := {lookup(inv,0,n)}\n"
    data += f"""
structure At (r : Point {2*p}) : Prop where
  valid : ∀ i : Fin 5, ∀ a : Fin {n//2+1},
    (mask (2^i.val*{p}) (r.val%(2^i.val*{p}))).testBit a.val = true → Good {2*p} a.val r.val
  scaled : ¬{p} ∣ r.val → 8 ∣ r.val →
    multiplier r.val < {n} ∧ multiplier r.val%2 = 1 ∧ ¬{p} ∣ multiplier r.val ∧
    (multiplier r.val*r.val%{n} = 8 ∨ multiplier r.val*r.val%{n} = 16)
  domain : ¬{p} ∣ r.val → (Extra.fold {p} r).val%{p} ∈ pool
  parity : (Extra.fold {p} r).val%2 = r.val%2
  undo : ∀ a : Fin {n//2+1}, Good {2*p} a.val (Extra.fold {p} r).val → Good {2*p} a.val r.val
"""
    write("Data", ["ExtraReader", "PortableChunks"], data)
    for b in range(p):
        body=f"""
private def point (k : Fin {width}) : Point {2*p} := blockPoint {n} {width} (by decide) {b} k
"""
        for i,d in enumerate(ds):
            body+=f"""
private theorem valid{i} : ∀ k : Fin 16, ∀ a : Fin {n//2+1},
    (mask {d} ((point k).val%{d})).testBit a.val = true → Good {2*p} a.val (point k).val := by
  unfold Good
  decide
"""
        body+=f"""
private theorem scaling : ∀ k : Fin 16, ¬{p} ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < {n} ∧ multiplier (point k).val%2 = 1 ∧ ¬{p} ∣ multiplier (point k).val ∧
    (multiplier (point k).val*(point k).val%{n} = 8 ∨ multiplier (point k).val*(point k).val%{n} = 16) := by decide

private theorem dom : ∀ k : Fin 16, ¬{p} ∣ (point k).val → (Extra.fold {p} (point k)).val%{p} ∈ pool := by decide
private theorem par : ∀ k : Fin 16, (Extra.fold {p} (point k)).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin {n//2+1}, Good {2*p} a.val (Extra.fold {p} (point k)).val →
    Good {2*p} a.val (point k).val := by unfold Good; decide

theorem block{b} (k : Fin 16) : At (blockPoint {n} 16 (by decide) {b} k) := by
  refine ⟨?_,scaling k,dom k,par k,undo k⟩
  intro i
  fin_cases i
""" + "".join(f"  · exact valid{i} k\n" for i in range(5))
        write(f"Row{b}",[f"{group}.Data"],body)
    for a in (8,16):
        body=f"""
theorem root{a} : cover {p} mask (Extra.layers {2*p} {a} mask 4 {p}) 6 pool []
    (Extra.anchor {2*p} {a} mask &&& early) = true := by decide
"""
        write(f"Tree{a}",[f"{group}.Data"],body)
    body=f"""
private theorem facts (r : Point {2*p}) : At r := by
  apply forall_of_blocks (N := {n}) (B := 16) (blocks := {p}) (by decide) (by decide) (by decide) At _ r
  intro b k
  fin_cases b
""" + "".join(f"  · exact block{b} k\n" for b in range(p))
    body+=f"""
theorem grid : DoubleGrid {p} := by
  have levels (i : ℕ) (hi : i ≤ 4) : CoverTree.RowOK {2*p} mask (2^i*{p}) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK {2*p} mask {n} := levels 4 (by decide)
  apply doubleGrid_of_anchors (by decide) pool
  · refine ⟨?_,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom odds
    rcases hA with rfl | rfl
""" + "".join(f"    · exact Extra.solve_of_checked (by decide) 4 {p} (by decide) mask last levels pool early root{a} ys len dom odds\n" for a in (8,16)) + "\n#print axioms grid\n"
    write("Grid", [f"{group}.Row{b}" for b in range(p)] + [f"{group}.Tree{a}" for a in (8,16)], body)

if __name__ == "__main__":
    for prime in map(int, sys.argv[1:]): emit(prime)
