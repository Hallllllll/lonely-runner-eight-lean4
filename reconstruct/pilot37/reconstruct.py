"""Render two Lean modules from a measured prime's masks and first-branch table."""
import argparse
import csv
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('--measurements', type=Path, default=Path('logs'))
parser.add_argument('--output', type=Path, default=Path('.'))
args=parser.parse_args()
args.output.mkdir(parents=True,exist_ok=True)

def read_table(name):
    with (args.measurements/(name+'.tsv')).open() as f:
        return list(csv.DictReader(f,delimiter='\t'))

def lookup(values,lo,hi):
    if hi-lo==1:return f'(nat_lit {values[lo]})'
    mid=(lo+hi)//2
    return f'(if Nat.ble x (nat_lit {mid-1}) then {lookup(values,lo,mid)} else {lookup(values,mid,hi)})'

def list_literal(xs):
    return '['+','.join(map(str,xs))+']'

all_rows=read_table('universal')
stages=sorted({int(r['d']) for r in all_rows})
p=stages[0]
assert stages==[p,2*p,4*p,8*p]
module=f'Cover{p}'
namespace=f'LonelyRunner.Seven.Pilot{p}'
header='-- SPDX-License-Identifier: Apache-2.0\n'
opening=f'namespace {namespace}\nopen CoverTree\nset_option maxHeartbeats 0\nset_option maxRecDepth 32768\n'
end=f'\nend {namespace}\n'
body=header+'import CoverTree\n\n'+opening
for d in stages:
    rs=[r for r in all_rows if int(r['d'])==d]
    assert [int(r['x']) for r in rs]==list(range(d))
    body+=f'\ndef mask{d} (x : Nat) : Nat :=\n  '+lookup([r['mask'] for r in rs],0,d)+'\n'
body+='\ndef mask (d : Nat) : Nat → Nat :=\n  '
body+=''.join(f'if d = {d} then mask{d} else ' for d in stages[:-1])+f'mask{stages[-1]}\n'
for d in stages:
    body+=f'\ntheorem table{d} : CoverTree.RowOK {p} mask {d} := by\n  unfold CoverTree.RowOK Good\n  decide\n'
(args.output/(module+'Tables.lean')).write_text(body+end)

rs=read_table('root')
assert rs and len(set(r['root'] for r in rs))==1
body=header+f'import {module}Tables\n\n'+opening
tree=f'cover {p} mask (layers {p} mask 3 {p})'
for r in rs:
    body+=f"\ntheorem branch{r['x']} : {tree} 5 [{r['pool']}] [{r['x']}]\n    {r['childmask']} = true := by decide\n"
body+='\ndef pool : List ℕ := '+list_literal(range(1,1+p//2))+'\n'
body+='\ndef early : ℕ := '+rs[0]['root']+'\n'
body+=f'\ntheorem checked : {tree} 6 pool [] (anchor {p} mask &&& early) = true := by\n'
chain='true'
for r in reversed(rs):
    chain=f"({tree} 5 [{r['pool']}] [{r['x']}] {r['childmask']} && {chain})"
body+='  change '+chain+' = true\n  simp only ['+','.join('branch'+r['x'] for r in rs)+',Bool.and_self]\n'
(args.output/(module+'Cases.lean')).write_text(body+end)
