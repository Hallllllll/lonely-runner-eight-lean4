"""Reconstruct p127 source text from recorded integers and locally authored proof templates.

This performs string formatting and source digest checks only. The numeric tables,
tree paths, branch pools and masks all come from the EPYC measurements.
"""
import csv
import hashlib
from pathlib import Path
import shutil

def rows(p):
    with Path(p).open() as stream:
        return list(csv.DictReader(stream,delimiter='\t'))

dest=Path('p127-freeze/C1')
out=dest/'P127'
out.mkdir(parents=True,exist_ok=True)
records=rows('logs/p127/replay.tsv')+rows('logs/common-replay.tsv')
expected={r['module']:r['source_sha256'] for r in records}
def put(module, imports, body):
    source=('-- SPDX-License-Identifier: Apache-2.0\n'+''.join('import '+n+'\n' for n in imports)
        +'namespace LonelyRunner.Seven.Fast.P127\nopen CoverTree\nset_option maxRecDepth 65536\n'
        +'set_option maxHeartbeats 0\nset_option exponentiation.threshold 1000000\n'+body
        +'\nend LonelyRunner.Seven.Fast.P127\n').encode()
    assert hashlib.sha256(source).hexdigest()==expected['C1.P127.'+module],module
    (out/(module+'.lean')).write_bytes(source)

tables={}
for r in rows('logs/p127/literals.tsv'):
    values=tables.setdefault(r['table'],[])
    assert len(values)==int(r['index'])
    values.append(r['hex_value'])
def lookup(field):
    vals=tables[field]
    def fmt(lo,hi):
        if hi-lo==1: return '(nat_lit 0x'+vals[lo]+')'
        mid=(lo+hi)//2
        return f'(if Nat.ble x {mid-1} then {fmt(lo,mid)} else {fmt(mid,hi)})'
    return f'def {field} (x : Nat) := {fmt(0,len(vals))}\n'

part=''.join(lookup(f'row{d}') for d in (127,254,508,1016))
part+='def mask (d : Nat) : Nat → Nat := if d=127 then row127 else if d=254 then row254 else if d=508 then row508 else row1016\n'
part+=lookup('col')+lookup('raw')+'''def neg := negAt 63 64 raw
theorem neg_ok : NegOK 63 (mask 127) neg := negAt_ok (col:=col) (by decide +kernel) (by decide +kernel)
'''
pool=','.join(map(str,range(1,64)))
root=rows('inputs/127/root.tsv')[0]['root']
put('Data',['C1.Columns'],part+f'def pool : List Nat := [{pool}]\ndef early : Nat := {root}\n')
put('CubeData',['C1.P127.Data','C1.Triple'],lookup('raw3')+'''def neg3 := negThree 63 64 raw3
theorem neg3_ok : ThreeOK 63 (mask 127) neg3 := negThree_ok (col:=col) (by decide +kernel) (by decide +kernel)
''')

words=[]
for first in (0,4,8,12):
    name=f'Word{first:03}'
    words.append('C1.P127.'+name)
    put(name,['C1.P127.Data','C1.Arithmetic'],''.join(
        f'theorem word{i} : ∀ r : Fin 64, let x:=({64*i}+r.val)%1016; mask 1016 x=word 127 x 509 := by decide +kernel\n'
        for i in range(first,first+4)))
body='''theorem row_words (r : Point 127) : mask 1016 r.val = word 127 r.val 509 := by
  let k : Fin 64 := ⟨r.val%64,Nat.mod_lt _ (by decide)⟩
  have hd : r.val/64 < 16 := by have := r.isLt; change r.val < 1016 at this; omega
  have point : (r.val/64*64+k.val)%1016=r.val := by simp only [k,Nat.div_add_mod',Nat.mod_eq_of_lt r.isLt]
  generalize hn : r.val/64=n at hd point
  interval_cases n
'''
body+=''.join(f'  · simpa only [show {i}*64={64*i} from rfl,point] using word{i} k\n' for i in range(16))
body+='\n'+lookup('factor')+'''theorem reader : ReadOK 127 pool := by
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
'''
put('Reader',words,body)
exprs=[]
roots=[]
branches=[]
for i,r in enumerate(sorted((r for r in rows('inputs/127/nodes.tsv') if r['path'].isdigit()),key=lambda r:int(r['path']))):
    exp=f"cover 127 mask (layers 127 mask 3 127) 5 [{r['pool']}] [{r['path']}] {int(r['u'],16)}"
    name=f'Root{i:02}'
    branch='branch'+r['path']
    put(name,['C1.P127.CubeData','C1.Tree'],f'theorem {branch} : {exp}=true := by\n  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))\n  decide +kernel\n')
    roots.append('C1.P127.'+name)
    exprs.append(exp)
    branches.append(branch)
conj='true'
for exp in reversed(exprs):
    conj=f'({exp} && {conj})'
put('Grid',roots+['C1.P127.Reader'],'theorem checked : cover 127 mask (layers 127 mask 3 127) 6 pool [] (anchor 127 mask &&& early)=true := by\n'
    +f'  change {conj}=true\n  simp only ['+','.join(branches)+',Bool.and_self]\n'
    +'theorem grid : GridCloses 127 := gridCloses_of_cover (by decide) (by decide) mask rows pool reader early checked\n#print axioms grid\n')
for r in rows('logs/common-replay.tsv'):
    f=Path(r['module'].replace('.','/')+'.lean')
    assert hashlib.sha256(f.read_bytes()).hexdigest()==r['source_sha256']
    shutil.copyfile(f,dest/f.name)
assert len(list(out.glob('*.lean')))==23
print('23 prime sources and 5 common sources match their exact replay digests')
