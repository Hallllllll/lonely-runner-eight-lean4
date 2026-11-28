"""Render only inside the owned EPYC tmux session. Inputs are measured TSVs."""
from pathlib import Path
import csv, sys, os, subprocess
assert os.sched_getaffinity(0)<=set(range(8,14))
assert subprocess.check_output(['tmux','display-message','-p','-t',os.environ['TMUX_PANE'],'#{session_name}'],text=True).strip()=='lonely_runner_opt'
seven=Path('../unrestricted_base/seven')
def measured(p,filename):
    override=os.environ.get('C1_MEASUREMENTS')
    if override:return Path(override)/str(p)/filename
    return seven/f'campaign/measurements/{p}'/filename
def rows(file):
    with file.open() as f:return list(csv.DictReader(f,delimiter='\t'))
def lookup(vals,x='x'):
    def rec(lo,hi):
        if hi==lo+1:return f'(nat_lit 0x{vals[lo]:x})'
        m=(hi+lo)//2
        return f'(if Nat.ble {x} {m-1} then {rec(lo,m)} else {rec(m,hi)})'
    return rec(0,len(vals))
def write(p,module,imports,body):
    dest=Path('C1')/f'P{p}'/(module+'.lean')
    dest.parent.mkdir(exist_ok=True,parents=True)
    dest.write_text('-- SPDX-License-Identifier: Apache-2.0\n'+''.join('import '+m+'\n' for m in imports)+f'namespace LonelyRunner.Seven.Fast.P{p}\nopen CoverTree\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 1000000\n'+body+f'\nend LonelyRunner.Seven.Fast.P{p}\n')
def data(p):
    w=p//2; m=w+1; D=8*p
    rr=rows(measured(p,'universal.tsv'))
    mask={d:[int(r['mask']) for r in rr if int(r['d'])==d] for d in [p,2*p,4*p,D]}
    cols=[sum(((mask[p][i+1]>>(8*k))&1)<<i for i in range(w)) for k in range(m)]
    full=(1<<(w*w))-1
    raw=[full^sum((v if (v>>j)&1 else 0)<<(w*j) for j in range(w)) for v in cols]
    body=''.join(f'def row{d} (x : Nat) := {lookup(arr)}\n' for d,arr in mask.items())
    body+=f'def mask (d : Nat) : Nat → Nat := if d={p} then row{p} else if d={2*p} then row{2*p} else if d={4*p} then row{4*p} else row{D}\n'
    body+=f'def col (x : Nat) := {lookup(cols)}\ndef raw (x : Nat) := {lookup(raw)}\n'
    body+=f'def neg := negAt {w} {m} raw\ntheorem neg_ok : NegOK {w} (mask {p}) neg := negAt_ok (col:=col) (by decide +kernel) (by decide +kernel)\n'
    root=int(rows(measured(p,'root.tsv'))[0]['root'])
    pool=','.join(map(str,range(1,w+1)))
    body+=f'def pool : List Nat := [{pool}]\ndef early : Nat := {root}\n'
    write(p,'Data',['C1.Columns'],body)
    if p not in (97,163) or os.environ.get('C1_CORE_ONLY'):return
    sample=rows(seven/f'pilot43/logs/bench-{p}.tsv')
    for fast in [False,True]:
        body=''
        for i,r in enumerate(sample):
            args=f"3 [{r['pool']}] [{r['acc']}] {int(r['mask_hex'],16)}"
            leaf=f'(layers {p} mask 3 {p})'
            body+=f'theorem sample{i} : cover {p} mask {leaf} {args}=true := by\n'
            if fast:body+='  apply test_sound neg_ok (dom_of_all (by decide +kernel))\n'
            body+='  decide +kernel\n'
        write(p,'Speed' if fast else 'Legacy',[f'C1.P{p}.Data'],body)
if __name__=='__main__':
    for arg in sys.argv[1:]:data(int(arg))
