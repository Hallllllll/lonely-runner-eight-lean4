"""Assemble a source-only Lake project from the measured closure and coordinator head."""
import argparse
import csv
import json
from pathlib import Path
import re
import shutil
from inventory import IMPORT, EXT, code, sha

HERE=Path(__file__).resolve().parent
WORK=HERE.parent
BASE=WORK/"joint_release/proof"
HEADS=("Eight","EightSpec","SevenCompletion")
LOWER=("BaseFour","BaseFive","SixBase")
PRIMES=(47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163)
LICENSES=(
    (BASE/"LICENSE-Conjectures","LICENSE-Conjectures"),
    (BASE/"LICENSE-Research07","LICENSE-Research07"),
    (HERE/"LICENSE-seven","LICENSE-seven"),
)

def stage_provenance(dest,alternate,prefix127):
    seven=WORK/"unrestricted_base/seven"
    names=["logs/masks.tsv","pilot37/logs/universal.tsv","pilot37/logs/root.tsv",
           "pilot43/logs/43/universal.tsv","pilot43/logs/43/root.tsv"]
    limit=73 if prefix127 or alternate else 163
    for p in (p for p in PRIMES if p<=limit):
        names.extend(f"campaign/measurements/{p}/{part}.tsv" for part in ("universal","root","nodes"))
        names.append(f"campaign/plans/{p}.json")
    inputs={f"measurements/seven/{n}":seven/n for n in names}
    if alternate or prefix127:
        kernel=WORK/"cpu_eight_kernel"
        cap=127 if prefix127 else 113
        for p in (p for p in PRIMES if 79<=p<=cap):
            for part in ("universal","root","nodes"):
                n=f"{p}/{part}.tsv"
                inputs[f"measurements/c1/{n}"]=kernel/"inputs"/n
            name=f"cubes-{p}.tsv"
            original=kernel/"logs"/name
            inputs[f"measurements/c1/{name}"]=original if original.is_file() else HERE/"prefix127-final"/name
    for n in ("reconstruct.py","pilot37/reconstruct.py","campaign/render.py"):
        inputs[f"reconstruct/{n}"]=HERE/"portable-render"/n
    inputs["reconstruct/check_measurements.py"]=HERE/"check_measurements.py"
    rows=[]
    for name,src in sorted(inputs.items()):
        out=dest/name
        out.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,out)
        rows.append(f"{sha(out)}  {name}\n")
    (dest/"measurements.sha256").write_text("".join(rows))

def assemble(dest,head,inventory,alternate,prefix127):
    with inventory.open() as f:
        table={r["module"]:r for r in csv.DictReader(f,delimiter="\t")}
    paths={name:WORK/r["workspace_path"] for name,r in table.items()}
    for name in HEADS:
        paths[name]=head/(name+".lean")
    chosen={}
    active=set()
    def visit(name):
        if name in chosen:
            return
        if name not in paths:
            if name.split(".")[0] in EXT:
                return
            raise ValueError("missing selected dependency "+name)
        if name in active:
            raise ValueError("cyclic dependency "+name)
        path=paths[name]
        digest=sha(path)
        if name in table and digest!=table[name]["sha256"]:
            raise ValueError("source changed since inventory: "+name)
        active.add(name)
        for decl in IMPORT.finditer(code(path.read_text())):
            for dep in decl[1].split():
                if not re.fullmatch(r"[\w.']+",dep):
                    raise ValueError("unsupported import syntax "+name)
                visit(dep)
        active.remove(name)
        chosen[name]=(path,digest)
    for root in ("Eight",*LOWER):
        visit(root)
    if not set(HEADS)<=chosen.keys():
        raise ValueError("Eight does not reach both coordinator modules")
    if chosen.keys()!=table.keys():
        raise ValueError("selected closure does not match the final inventory")
    late=re.compile(r"Campaign\.P(\d+)\.")
    limit=127 if prefix127 else 113
    if (alternate or prefix127) and any(m and int(m[1])>limit for m in map(late.match,chosen)):
        raise ValueError("alternate closure contains late campaign modules")
    if prefix127 and ("C1.P127.Grid" not in chosen or any(n.startswith("GuardP17.") for n in chosen)):
        raise ValueError("unexpected prefix127 route")
    dest.mkdir(parents=True,exist_ok=False)
    for name,(path,_) in chosen.items():
        out=dest/(name.replace(".","/")+".lean")
        out.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,out)
    for src,name in LICENSES:
        shutil.copyfile(src,dest/name)
    shutil.copyfile(BASE/"lean-toolchain",dest/"lean-toolchain")
    pins=json.loads((BASE/"lake-manifest.json").read_text())
    if any(p["type"]!="git" for p in pins["packages"]):
        raise ValueError("base dependency pins unexpectedly include local paths")
    pins["name"]="lonely_runner_eight"
    (dest/"lake-manifest.json").write_text(json.dumps(pins,indent=2)+"\n")
    mathlib=next(p for p in pins["packages"] if p["name"]=="mathlib")
    roots=json.dumps(sorted(chosen))
    (dest/"lakefile.toml").write_text(f'''name = "lonely_runner_eight"
defaultTargets = ["Review"]

[[require]]
name = "mathlib"
git = "{mathlib['url']}"
rev = "{mathlib['rev']}"

[[lean_lib]]
name = "Review"
roots = {roots}
''')
    (dest/"sources.sha256").write_text("".join(
        f"{value[1]}  {name.replace('.','/')}.lean\n" for name,value in sorted(chosen.items())))
    (dest/"exact-modules.txt").write_text("\n".join(sorted(chosen))+"\n")
    shutil.copyfile(BASE/"research07-upstream.tsv",dest/"research07-upstream.tsv")
    readme="README-prefix127.md" if prefix127 else "README-alternate.md" if alternate else "README.md"
    shutil.copyfile(HERE/readme,dest/"README.md")
    stage_provenance(dest,alternate,prefix127)
    print(len(chosen),"source modules",sum(p.stat().st_size for p,_ in chosen.values()),"source bytes")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--head",type=Path,required=True)
    p.add_argument("--dest",type=Path,required=True)
    p.add_argument("--inventory",type=Path)
    route=p.add_mutually_exclusive_group()
    route.add_argument("--alternate",action="store_true")
    route.add_argument("--prefix127",action="store_true")
    a=p.parse_args()
    default="prefix127-final/closure.tsv" if a.prefix127 else "alternate-final/closure.tsv" if a.alternate else "closure.tsv"
    assemble(a.dest,a.head,a.inventory or HERE/default,a.alternate,a.prefix127)
