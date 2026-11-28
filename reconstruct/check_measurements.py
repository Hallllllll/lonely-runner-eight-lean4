"""Independently check mask arithmetic, root splits and measured upper states."""
import csv
from pathlib import Path

def table(path):
    with path.open() as f:
        return list(csv.DictReader(f,delimiter="\t"))

def ints(txt):
    return tuple(map(int,txt.split(","))) if txt else ()

def masks(p, rows, dcol, xcol):
    mod=8*p
    good=[sum(1<<a for a in range(1,4*p+1) if p <= a*x%mod <= 7*p) for x in range(mod)]
    found={}
    for row in rows:
        d,x,value=int(row[dcol]),int(row[xcol]),int(row["mask"])
        if d not in (p,2*p,4*p,8*p) or not 0<=x<d or (d,x) in found:
            raise ValueError("invalid universal mask address")
        expected=(1<<(4*p+1))-1
        for z in range(x,mod,d):
            expected &= good[z]
        if value!=expected:
            raise ValueError(f"arithmetic mask differs at {p}/{d}/{x}")
        found[d,x]=value
    if len(found)!=15*p:
        raise ValueError("incomplete universal masks")
    return found

def branch(pool,u,row):
    pivot=u.bit_length()-1
    for x in pool:
        if u and (row[x]>>pivot)&1:
            continue
        yield x,pool,u&row[x]
        pool=tuple(k for k in pool if k!=x)

def verify(p,directory,nodes=False):
    arithmetic=masks(p,table(directory/"universal.tsv"),"d","x")
    row=[arithmetic[p,k] for k in range(p)]
    root=arithmetic[8*p,8]&sum(1<<a for a in range(8,4*p+1,8))
    start=tuple(range(1,p//2+1))
    rows=table(directory/"root.tsv")
    expected=[(root,root.bit_length()-1,x,pool,child) for x,pool,child in branch(start,root,row)]
    actual=[(int(r["root"]),int(r["pivot"]),int(r["x"]),ints(r["pool"]),int(r["childmask"])) for r in rows]
    if actual!=expected:
        raise ValueError(f"wrong root partition at {p}")
    count=census_base=census_split=0
    if nodes:
        records={}
        for r in table(directory/"nodes.tsv"):
            path=ints(r["path"])
            if len(path)>3 or path in records:
                raise ValueError(f"repeated or invalid upper node at {p}")
            records[path]=(ints(r["pool"]),int(r["u"],16),int(r["base"]),int(r["splits"]))
        count=len(records)
        def walk(path,pool,u):
            stored,mask,bas,splits=records.pop(path)
            if stored!=pool or mask!=u or bas<0 or splits<0:
                raise ValueError(f"wrong state at {p}/{path}")
            if len(path)<3:
                totals=[walk(path+(x,),q,c) for x,q,c in branch(pool,u,row)]
                if bas!=1+sum(b for b,_ in totals) or splits!=sum(s for _,s in totals):
                    raise ValueError(f"census sum mismatch at {p}/{path}")
            return bas,splits
        census_base,census_split=walk((),start,root)
        if records:
            raise ValueError("dangling upper node")
    return len(arithmetic),len(rows),count,census_base,census_split

def main(seven):
    print("prime\tmask_rows\troot_children\tupper_states\tcensus_base\tcensus_splits")
    first={}
    for r in table(seven/"logs/masks.tsv"):
        d,x,value=int(r["denom"]),int(r["residue"]),int(r["mask"])
        if d not in (31,62,124,248) or not 0<=x<d or (d,x) in first:
            raise ValueError("invalid 31-grid address")
        expected=sum(1<<a for a in range(1,125) if a%(248//d)==0 and 31<=a*x%248<=217)
        if value!=expected:
            raise ValueError("31-grid scaled-mask difference")
        first[d,x]=value
    if len(first)!=465:
        raise ValueError("incomplete 31-grid mask table")
    print(31,len(first),0,0,0,0,sep="\t")
    for prime,path in ((37,seven/"pilot37/logs"),(43,seven/"pilot43/logs/43")):
        print(prime,*verify(prime,path),sep="\t")
    for d in sorted((seven/"campaign/measurements").iterdir(),key=lambda p:int(p.name)):
        print(d.name,*verify(int(d.name),d,True),sep="\t")

if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data",type=Path,nargs="?",default=Path.cwd().parent/"unrestricted_base/seven")
    main(parser.parse_args().data)
