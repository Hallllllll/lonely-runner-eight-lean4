"""Read-only source closure inventory for the provisional standalone n=8 project."""
import csv
import hashlib
import re
from pathlib import Path
import argparse

WORK=Path(__file__).resolve().parent.parent
SOURCES={
 "campaign":WORK/"unrestricted_base/seven/campaign",
 "blocks":WORK/"unrestricted_base/seven/pilot43/shards",
 "addendum":WORK/"joint_release/addendum",
 "proof":WORK/"joint_release/proof",
}
# Only the project-local dependency roots enter the closure.
LOWER=("BaseFour","BaseFive","SixBase")
ALT_ROOTS={
 "link":WORK/"cpu_eight_final/link",
 "extra":WORK/"cpu_eight_final/extra",
 "guard":WORK/"cpu_eight_final/guard",
 "geometry":WORK/"cpu_eight_geometry",
 "kernel":WORK/"cpu_eight_kernel",
}
IMPORT=re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?(.+)$",re.M)
RUNTIME=re.compile(r"\b(?:readFile|readBinFile|include_str|include_bytes|include_file|loadFile)\b")
EXT={"Mathlib","Lean","Std","Init","Aesop","Batteries","Qq","ProofWidgets","ImportGraph",
     "Plausible","LeanSearchClient"}


def code(txt):
    """Strip line and nested block comments while ignoring their delimiters in strings."""
    out=[]
    i=depth=0
    while i<len(txt):
        if txt.startswith("/-",i):
            depth+=1
            i+=2
        elif depth:
            if txt.startswith("-/",i):
                depth-=1
                i+=2
            else:
                if txt[i]=="\n":
                    out.append("\n")
                i+=1
        elif txt.startswith("--",i):
            e=txt.find("\n",i)
            i=len(txt) if e<0 else e
        elif txt[i]=='"':
            m=re.match(r'"(?:[^"\\]|\\.)*"',txt[i:])
            if not m:
                raise ValueError("malformed string")
            out.append(m[0])
            i+=m.end()
        else:
            out.append(txt[i]); i+=1
    if depth:
        raise ValueError("unterminated comment")
    return "".join(out)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roots",nargs="*")
    route=parser.add_mutually_exclusive_group()
    route.add_argument("--alternate",action="store_true")
    route.add_argument("--prefix127",action="store_true")
    parser.add_argument("--head-dir",type=Path)
    parser.add_argument("--output",type=Path,default=Path.cwd())
    args=parser.parse_args()
    if args.prefix127:
        args.alternate=True
        args.head_dir=args.head_dir or WORK/"cpu_eight_final/prefix127"
    limit=127 if args.prefix127 else 113
    heads=args.roots or (["Eight",*LOWER] if args.alternate else ["Campaign.P163.Seal",*LOWER])
    roots=dict(SOURCES)
    final=WORK/"cpu_eight_final"
    if args.alternate:
        roots={**ALT_ROOTS,**roots}
        roots={"integrated":(args.head_dir or final).resolve(),**roots}
    elif final.is_dir():
        roots={"integrated":final,**roots}
    mapping={}
    for name,root in roots.items():
        for f in sorted(root.glob("*.lean") if args.alternate and name=="integrated" else root.rglob("*.lean")):
            rel=f.relative_to(root)
            if any(x.startswith(".") for x in rel.parts):
                continue
            if name=="campaign" and rel.parts[0]!="Campaign":
                continue
            key=".".join(rel.with_suffix("").parts)
            mapping.setdefault(key,[]).append((name,root,f))
    done={}
    active=set()
    edges=[]
    runtime=[]
    external=set()
    unresolved=set()
    def visit(name):
        if name in done:
            return
        if name in active:
            raise ValueError("cyclic project import")
        late=re.match(r"Campaign\.P(\d+)\.",name)
        if args.alternate and late and int(late[1])>limit:
            raise ValueError("alternate route reaches a late campaign prime: "+name)
        fast=re.match(r"C1\.P(\d+)\.",name)
        if args.prefix127 and (name.startswith("GuardP17.") or fast and int(fast[1])>127):
            raise ValueError("prefix127 route reaches an excluded grid: "+name)
        if name not in mapping:
            (external if name.split(".")[0] in EXT else unresolved).add(name)
            return
        active.add(name)
        origin,root,path=mapping[name][0]
        if any(sha(other)!=sha(path) for _,_,other in mapping[name][1:]):
            raise ValueError("conflicting reachable module "+name)
        src=code(path.read_text())
        imports=[]
        for m in IMPORT.finditer(src):
            for dep in m[1].split():
                if not re.fullmatch(r"[\w.']+",dep):
                    raise ValueError("unsupported import "+name)
                imports.append(dep)
                edges.append((name,dep,"project" if dep in mapping else "external"))
                visit(dep)
        for no,line in enumerate(src.splitlines(),1):
            if RUNTIME.search(line):
                runtime.append((name,no,line.strip()))
        active.remove(name)
        done[name]=(origin,path.relative_to(WORK).as_posix(),path.stat().st_size,sha(path),",".join(imports))
    for root in heads:
        visit(root)
    args.output.mkdir(parents=True,exist_ok=True)
    for filename,headers,rows in (
      ("closure.tsv",("module","origin","workspace_path","bytes","sha256","direct_imports"),((k,*v) for k,v in done.items())),
      ("import-edges.tsv",("parent","import","kind"),sorted(edges)),
      ("runtime-files.tsv",("module","line","expression"),runtime),
      ("external-imports.tsv",("module",),((k,) for k in sorted(external))),
      ("unresolved.tsv",("module",),((k,) for k in sorted(unresolved)))):
        with (args.output/filename).open("w") as f:
            w=csv.writer(f,delimiter="\t",lineterminator="\n")
            w.writerow(headers);w.writerows(rows)
    print("heads",",".join(heads))
    print("project",len(done),"edges",len(edges),"source_bytes",sum(v[2] for v in done.values()),
          "external",len(external),"unresolved",len(unresolved),"runtime_sites",len(runtime))
    for group in roots:
        chosen=[v for v in done.values() if v[0]==group]
        print(group,len(chosen),sum(v[2] for v in chosen))
    return bool(unresolved)


if __name__=="__main__":
    raise SystemExit(main())
