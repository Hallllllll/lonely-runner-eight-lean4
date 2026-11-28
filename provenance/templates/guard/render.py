"""Generate doubled-grid tree inputs and bounded arithmetic proofs."""
from pathlib import Path
import sys

def lookup(table, lo, hi):
    if hi - lo == 1:
        return f"(nat_lit {table[lo]})"
    mid = (lo + hi) // 2
    return f"(if x ≤ {mid-1} then {lookup(table, lo, mid)} else {lookup(table, mid, hi)})"

def emit(p):
    depth = 4 if p == 19 else 5
    n = (2**depth)*p
    outer = n//8
    blocks = n//16
    anchors = [2**j for j in range(3,depth+1)]
    alist = str(anchors)
    eqs = " ∨ ".join(f"A = {a}" for a in anchors)
    width = 16
    group = f"GuardP{p}"
    dest = Path(group)
    dest.mkdir(exist_ok=True)
    def write(name, imports, body):
        (dest / (name + ".lean")).write_text(
            "-- SPDX-License-Identifier: Apache-2.0\n" + "".join(f"import {i}\n" for i in imports) +
            f"\nnamespace LonelyRunner.Seven.{group}\nopen CoverTree Guarded\n" +
            "set_option maxHeartbeats 0\nset_option maxRecDepth 65536\nset_option exponentiation.threshold 2048\n" +
            body + f"\nend LonelyRunner.Seven.{group}\n")
    ds = [p << i for i in range(depth+1)]
    tables = {n: [sum(1 << a for a in range(1,n//2+1) if n <= 8*((a*x)%n) <= 7*n) for x in range(n)]}
    for d in reversed(ds[:-1]):
        tables[d] = [tables[2*d][x] & tables[2*d][x+d] for x in range(d)]
    data = ""
    for d in ds:
        data += f"\ndef at{d} (x : ℕ) : ℕ :=\n  {lookup(tables[d],0,d)}\n"
    data += "\ndef mask (d : ℕ) : ℕ → ℕ := " + "".join(f"if d = {d} then at{d} else " for d in ds[:-1]) + f"at{n}\n"
    pool = list(range(1, p//2+1))
    early = sum(1 << a for a in range(2**depth,n//2+1,2**depth))
    data += f"def pool : List ℕ := {pool}\ndef early : ℕ := {early}\n"
    inv = [next((c for c in range(1,n,2) if c%p and c*r%n in anchors),0) if r%p and r%8 == 0 else 0 for r in range(n)]
    data += f"def multiplier (x : ℕ) : ℕ := {lookup(inv,0,n)}\n"
    data += f"""
structure At (r : Point {outer}) : Prop where
  valid : ∀ i : Fin {depth+1}, ∀ a : Fin {n//2+1},
    (mask (2^i.val*{p}) (r.val%(2^i.val*{p}))).testBit a.val = true → Good {outer} a.val r.val
  scaled : ¬{p} ∣ r.val → 8 ∣ r.val →
    multiplier r.val < {n} ∧ multiplier r.val%2 = 1 ∧ ¬{p} ∣ multiplier r.val ∧
    multiplier r.val*r.val%{n} ∈ ({alist} : List ℕ)
  cls : vclass (Guarded.fold {p} (m := {outer}) r).val = vclass r.val
  domain : ¬{p} ∣ r.val → ((Guarded.fold {p} (m := {outer}) r)).val%{p} ∈ pool
  parity : ((Guarded.fold {p} (m := {outer}) r)).val%2 = r.val%2
  undo : ∀ a : Fin {n//2+1}, Good {outer} a.val ((Guarded.fold {p} (m := {outer}) r)).val → Good {outer} a.val r.val
"""
    write("Data", ["GuardReader", "PortableChunks"], data)
    for b in range(blocks):
        body=f"""
private def point (k : Fin {width}) : Point {outer} := blockPoint {n} {width} (by decide) {b} k
"""
        for i,d in enumerate(ds):
            body+=f"""
private theorem valid{i} : ∀ k : Fin 16, ∀ a : Fin {n//2+1},
    (mask {d} ((point k).val%{d})).testBit a.val = true → Good {outer} a.val (point k).val := by
  unfold Good
  decide
"""
        body+=f"""
private theorem scaling : ∀ k : Fin 16, ¬{p} ∣ (point k).val → 8 ∣ (point k).val →
    multiplier (point k).val < {n} ∧ multiplier (point k).val%2 = 1 ∧ ¬{p} ∣ multiplier (point k).val ∧
    multiplier (point k).val*(point k).val%{n} ∈ ({alist} : List ℕ) := by decide

private theorem cls : ∀ k : Fin 16, vclass (Guarded.fold {p} (m := {outer}) (point k)).val = vclass (point k).val := by decide
private theorem dom : ∀ k : Fin 16, ¬{p} ∣ (point k).val → ((Guarded.fold {p} (m := {outer}) (point k))).val%{p} ∈ pool := by decide
private theorem par : ∀ k : Fin 16, ((Guarded.fold {p} (m := {outer}) (point k))).val%2 = (point k).val%2 := by decide
private theorem undo : ∀ k : Fin 16, ∀ a : Fin {n//2+1}, Good {outer} a.val ((Guarded.fold {p} (m := {outer}) (point k))).val →
    Good {outer} a.val (point k).val := by unfold Good; decide

theorem block{b} (k : Fin 16) : At (blockPoint {n} 16 (by decide) {b} k) := by
  refine ⟨?_,scaling k,cls k,dom k,par k,undo k⟩
  intro i
  fin_cases i
""" + "".join(f"  · exact valid{i} k\n" for i in range(depth+1))
        write(f"Row{b}",[f"{group}.Data"],body)
    for a in anchors:
        body=f"""
theorem root{a} : cover {p} mask (Guarded.layers {outer} {a} mask {depth} {p}) 6 pool []
    (Extra.anchor {outer} {a} mask &&& early) = true := by decide
"""
        write(f"Tree{a}",[f"{group}.Data"],body)
    body=f"""
private theorem facts (r : Point {outer}) : At r := by
  apply forall_of_blocks (N := {n}) (B := 16) (blocks := {blocks}) (by decide) (by decide) (by decide) At _ r
  intro b k
  fin_cases b
""" + "".join(f"  · exact block{b} k\n" for b in range(blocks))
    body+=f"""
theorem grid : Guarded.Grid {p} {outer} := by
  have levels (i : ℕ) (hi : i ≤ {depth}) : CoverTree.RowOK {outer} mask (2^i*{p}) := fun r => (facts r).valid ⟨i,by omega⟩
  have last : CoverTree.RowOK {outer} mask {n} := levels {depth} (by decide)
  apply grid_of_anchors (by decide) (by decide) (by decide) {alist} pool
  · refine ⟨?_,fun r => (facts r).cls,fun r => (facts r).domain,fun r => (facts r).parity,fun r => (facts r).undo⟩
    intro r miss multiple
    obtain ⟨lt,odd,unit,eq⟩ := (facts r).scaled miss multiple
    exact ⟨⟨_,lt⟩,odd,unit,_,eq,rfl⟩
  · intro A hA ys len dom admiss odds
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
    rcases hA with {" | ".join("rfl" for _ in anchors)}
""" + "".join(f"    · exact Guarded.solve_of_checked (by decide) {depth} {p} (by decide) mask last levels pool early root{a} ys len dom admiss odds\n" for a in anchors) + "\n#print axioms grid\n"
    write("Grid", [f"{group}.Row{b}" for b in range(blocks)] + [f"{group}.Tree{a}" for a in anchors], body)

if __name__ == "__main__":
    for prime in map(int, sys.argv[1:]): emit(prime)
