from generate import *
def render(p):
    data=rows(measured(p,'nodes.tsv'))
    states={tuple(map(int,r['path'].split(','))) if r['path'] else ():r for r in data}
    leaf=f'(layers {p} mask 3 {p})'
    def expr(k):
        if not k:return f'cover {p} mask {leaf} 6 pool [] (anchor {p} mask &&& early)'
        r=states[k]
        return f"cover {p} mask {leaf} {6-len(k)} [{r['pool']}] [{','.join(map(str,reversed(k)))}] {int(r['u'],16)}"
    def name(k):return 'branch'+'_'.join(map(str,k)) if k else 'checked'
    deps=[f'C1.P{p}.CubeData','C1.Tree']
    if p in (97,163) and not os.environ.get('C1_CORE_ONLY'):
        sample=rows(seven/f'pilot43/logs/bench-{p}.tsv')
        b=''
        for i,r in enumerate(sample):
            k=tuple(reversed(list(map(int,r['acc'].split(',')))))
            b+=f'theorem cubeSample{i} : {expr(k)}=true := by\n  apply top_sound (n:=0) neg_ok neg3_ok (dom_of_all (by decide +kernel))\n  decide +kernel\n'
        write(p,'TripleSpeed',deps,b)
    # Split the root for bounded replay and graceful resumption.
    ks=sorted(k for k in states if len(k)==1)
    batches=[ks[i:i+1] for i in range(0,len(ks))]
    children=[]
    for j,keys in enumerate(batches):
        body=''
        for k in keys:
            body+=f'theorem {name(k)} : {expr(k)}=true := by\n  apply top_sound (n:=2) neg_ok neg3_ok (dom_of_all (by decide +kernel))\n  decide +kernel\n'
        m=f'Root{j:02}';write(p,m,deps,body);children.append(f'C1.P{p}.{m}')
    conj='true'
    for k in reversed(ks):conj=f'({expr(k)} && {conj})'
    body=f'theorem checked : {expr(())}=true := by\n  change {conj}=true\n  simp only ['+','.join(name(k) for k in ks)+',Bool.and_self]\n'
    body+=f'theorem grid : GridCloses {p} := gridCloses_of_cover (by decide) (by decide) mask rows pool reader early checked\n#print axioms grid\n'
    write(p,'Grid',[*children,f'C1.P{p}.Reader'],body)
if __name__=='__main__':render(int(sys.argv[1]))
