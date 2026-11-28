from generate import *
def reader(p):
    d=8*p; w=p//2
    co=[]
    for k in range(p):
        co.append(0 if k==0 else next(c for c in range(1,8*p,2) if c*k%p==1))
    b=f'def factor (x : Nat) := {lookup(co)}\n'
    b+=f'''theorem reader : ReadOK {p} pool := by
  constructor
  · have valid : ∀ r : Point {p}, ¬{p} ∣ r.val → 8 ∣ r.val →
        let c := factor (r.val/8)
        c<{d} ∧ c%2=1 ∧ ¬{p} ∣ c ∧ c*r.val%{d}=8 := by decide +kernel
    intro r hr h8
    obtain ⟨lt,odd,np,mul⟩ := valid r hr h8
    exact ⟨⟨_,lt⟩,odd,np,mul⟩
  · decide +kernel
  · decide +kernel
  · exact undoGood

theorem rows : ∀ i ≤ 3, CoverTree.RowOK {p} mask (2^i*{p}) := by
  have h3 : CoverTree.RowOK {p} mask {d} := finalRows mask row_words
  have h2 : CoverTree.RowOK {p} mask {4*p} := halfRows (by decide) mask (by decide +kernel) h3
  have h1 : CoverTree.RowOK {p} mask {2*p} := halfRows (by decide) mask (by decide +kernel) h2
  have h0 : CoverTree.RowOK {p} mask {p} := halfRows (by decide) mask (by decide +kernel) h1
  intro i hi
  interval_cases i <;> assumption
'''
    # Eight exact intervals keep each reduction and environment bounded.
    B=64; blocks=(d+B-1)//B
    batch=4; imported=[]
    for lo in range(0,blocks,batch):
        body=''
        for i in range(lo,min(lo+batch,blocks)):
            body+=f'theorem word{i} : ∀ r : Fin {B}, let x:=({i*B}+r.val)%{d}; mask {d} x=word {p} x {4*p+1} := by decide +kernel\n'
        mod=f'Word{lo:03}';write(p,mod,[f'C1.P{p}.Data','C1.Arithmetic'],body);imported.append(f'C1.P{p}.'+mod)
    body=f'''theorem row_words (r : Point {p}) : mask {d} r.val = word {p} r.val {4*p+1} := by
  let k : Fin {B} := ⟨r.val%{B},Nat.mod_lt _ (by decide)⟩
  have hd : r.val/{B} < {blocks} := by have := r.isLt; change r.val < {d} at this; omega
  have point : (r.val/{B}*{B}+k.val)%{d}=r.val := by simp only [k,Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
  generalize hn : r.val/{B}=n at hd point
  interval_cases n
'''
    for i in range(blocks):body+=f'  · simpa only [show {i}*{B}={i*B} from rfl,←point] using word{i} k\n'
    # Rewriting the target with point is simpler in the forward direction.
    body=body.replace(',←point',',point')
    write(p,'Reader',imported,body+'\n'+b)
if __name__=='__main__':reader(int(sys.argv[1]))
