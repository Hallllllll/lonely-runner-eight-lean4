"""Reconstruct campaign Lean sources locally from measured upper-tree states and rows."""
import argparse
import csv
import hashlib
import json
from pathlib import Path

PRIMES=[47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163]
def rows(path):
    with path.open() as f:return list(csv.DictReader(f,delimiter='\t'))
def digest(data):return hashlib.sha256(data).hexdigest()
def listlit(s):return '['+s+']'
def lookup(values,lo,hi):
    if hi-lo==1:return f'(nat_lit {values[lo]})'
    mid=(lo+hi)//2
    return f'(if Nat.ble x (nat_lit {mid-1}) then {lookup(values,lo,mid)} else {lookup(values,mid,hi)})'

def render(p,source,out):
    d=8*p
    W=4*p+1
    levels=[p,2*p,4*p,d]
    pool=','.join(map(str,range(1,p//2+1)))
    package=f'Campaign.P{p}'
    ns=f'LonelyRunner.Seven.Production.P{p}'
    modules=[]
    def save(name,deps,body):
        text='-- SPDX-License-Identifier: Apache-2.0\n'+''.join('import '+x+'\n' for x in deps)
        text+=f'\nnamespace {ns}\nopen CoverTree\nset_option maxRecDepth 65536\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 2048\n'+body+f'\nend {ns}\n'
        m=package+'.'+name
        path=out/(m.replace('.','/')+'.lean')
        path.parent.mkdir(parents=True,exist_ok=True)
        path.write_text(text)
        modules.append(dict(name=m,deps=deps,sha256=digest(text.encode())))
        return m

    data=rows(source/'universal.tsv')
    body=''
    for q in levels:
        picked=[r for r in data if int(r['d'])==q]
        assert [int(r['x']) for r in picked]==list(range(q))
        body+=f'\ndef mask{q} (x : Nat) : Nat :=\n  '+lookup([r['mask'] for r in picked],0,q)+'\n'
    nodes={tuple(map(int,r['path'].split(','))) if r['path'] else ():r for r in rows(source/'nodes.tsv')}
    children={k:[] for k in nodes}
    for k in nodes:
        if k:children[k[:-1]].append(k)
    for ks in children.values():ks.sort()
    early=int(nodes[()]['u'],16)
    body+='\ndef mask (d : Nat) : Nat → Nat :=\n  '+''.join(f'if d = {q} then mask{q} else ' for q in levels[:-1])+f'mask{d}\n'
    body+=f'\ndef pool : List ℕ := [{pool}]\ndef early : ℕ := {early}\n'
    dataMod=save('Data',['PortableChunks'],body)
    width=16 if p>=139 else 32
    blocks=(d+width-1)//width
    rowMods=[]
    for b in range(blocks):
        point=f'point{b}'
        body=f'\nprivate def {point} (k : Fin {width}) : Point {p} := blockPoint {d} {width} (by decide) {b} k\n'
        for q in levels:
            body+=f'\nprivate theorem v{b}_{q} : ∀ k : Fin {width}, ∀ a : Fin {W}, (mask {q} (({point} k).val%{q})).testBit a.val = true → Good {p} a.val ({point} k).val := by\n  unfold Good\n  decide\n'
        body+=f'''
private theorem scale{b} : ∀ k : Fin {width}, ¬{p} ∣ ({point} k).val → 8 ∣ ({point} k).val →
    ∃ c : Point {p}, c.val%2 = 1 ∧ ¬{p} ∣ c.val ∧ c.val*({point} k).val%{d} = 8 := by decide

private theorem domain{b} : ∀ k : Fin {width}, ¬{p} ∣ ({point} k).val → (CoverTree.orient {p} ({point} k)).val%{p} ∈ pool := by decide
private theorem parity{b} : ∀ k : Fin {width}, (CoverTree.orient {p} ({point} k)).val%2 = ({point} k).val%2 := by decide
private theorem undo{b} : ∀ k : Fin {width}, ∀ a : Fin {W}, Good {p} a.val (CoverTree.orient {p} ({point} k)).val → Good {p} a.val ({point} k).val := by
  unfold Good
  decide

theorem block{b} (k : Fin {width}) : FactsAt {p} mask pool (blockPoint {d} {width} (by decide) {b} k) := by
  refine ⟨?_,scale{b} k,domain{b} k,parity{b} k,undo{b} k⟩
  intro i hi
  interval_cases i
'''+''.join(f'  · exact v{b}_{q} k\n' for q in levels)
        rowMods.append(save(f'Row{b:03}',[dataMod],body))
    body=f'\ntheorem allRows (b : Fin {blocks}) (k : Fin {width}) : FactsAt {p} mask pool (blockPoint {d} {width} (by decide) b.val k) := by\n  obtain ⟨b,hb⟩ := b\n  interval_cases b\n'
    body+=''.join(f'  · exact block{b} k\n' for b in range(blocks))
    rowJoin=save('Rows',rowMods,body)

    tree=f'cover {p} mask (layers {p} mask 3 {p})'
    def expr(k):
        if not k:return f'{tree} 6 pool [] (anchor {p} mask &&& early)'
        return f"{tree} {6-len(k)} {listlit(nodes[k]['pool'])} [{','.join(map(str,reversed(k)))}] {int(nodes[k]['u'],16)}"
    def tag(k):return 'node'+'_'.join(map(str,k)) if k else 'treeRoot'
    def cost(k):return 0.00255*int(nodes[k]['base'])+0.00043*int(nodes[k]['splits'])
    leaves=[];parents=[]
    def plan(k):
        # Exercise every interface depth in the 47 pilot, including a multi-shard join.
        pilot=p==47 and k and k[0]==children[()][0][0] and len(k)<3
        if children[k] and (not k or cost(k)>72 or pilot):
            for child in children[k]:plan(child)
            parents.append(k)
        else:leaves.append(k)
    plan(())
    owner={}
    def bundle(keys,kind,limit):
        batch=[];costsum=0
        def flush():
            nonlocal batch,costsum
            if not batch:return
            deps=[dataMod];body=''
            for k in batch:
                body+=f'\ntheorem {tag(k)} : {expr(k)} = true := by\n'
                if kind=='Leaf':body+='  decide\n'
                else:
                    chain='true'
                    for c in reversed(children[k]):
                        chain=f'({expr(c)} && {chain})'
                        dep=owner[c]
                        if dep not in deps:deps.append(dep)
                    body+=f"  change {chain} = true\n  simp only [{','.join(tag(c) for c in children[k])},Bool.and_self]\n"
            mod=save(kind+str(len(modules)).zfill(4),deps,body)
            for k in batch:owner[k]=mod
            batch=[];costsum=0
        for k in keys:
            weight=cost(k) if kind=='Leaf' else len(children[k])+1
            if batch and costsum+weight>limit:flush()
            batch.append(k);costsum+=weight
        flush()
    bundle(leaves,'Leaf',72 if p!=47 else 5)
    for depth in (2,1,0):bundle([k for k in parents if len(k)==depth],'Join',80)
    i=PRIMES.index(p)
    prev='Cover43' if i==0 else f'Campaign.P{PRIMES[i-1]}.Seal'
    theorem='Pilot43.holds_seven_of_remaining24' if i==0 else f'Production.P{PRIMES[i-1]}.remaining'
    tail=f'primes.drop {4+i}'
    body=f'''
theorem grid : GridCloses {p} :=
  gridCloses_of_row_blocks (by decide) (by decide) mask pool {width} {blocks} (by decide) (by decide)
    allRows early treeRoot

theorem remaining (cert : ∀ q ∈ {tail}, GridCloses q) : Holds 7 := by
  apply {theorem}
  intro q hq
  have h : q = {p} ∨ q ∈ {tail} := List.mem_cons.mp hq
  rcases h with rfl | h
  · exact grid
  · exact cert q h

#print axioms grid
#print axioms remaining
'''
    if p==163:body+='\ntheorem holds_seven : Holds 7 := remaining (by intro q h; change q ∈ ([] : List ℕ) at h; cases h)\n#print axioms holds_seven\n'
    seal=save('Seal',[rowJoin,owner[()],prev],body)
    target=out/'plans';target.mkdir(exist_ok=True)
    (target/f'{p}.json').write_text(json.dumps(dict(p=p,modules=modules,seal=seal,row_width=width,
         row_blocks=blocks,frontier=len(leaves),joins=len(parents),max_depth=max(map(len,leaves)),
         peak_leaf_model_s=max(map(cost,leaves))),indent=1)+'\n')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('primes',type=int,nargs='+')
    parser.add_argument('--output',type=Path,default=Path('.'))
    args=parser.parse_args()
    for prime in args.primes:render(prime,Path('measurements')/str(prime),args.output)
