"""Assemble exact sources locally by formatting measured integers with local templates."""
import argparse
from collections import defaultdict
import csv
import os
from pathlib import Path
import re
import runpy
import shutil
import sys
import tempfile
import types

from assemble import HERE, WORK, assemble
from inventory import sha

HEAD = WORK / "cpu_eight_final/prefix127"
KERNEL = WORK / "cpu_eight_kernel"
FINAL = HERE / "prefix127-final"
FAST = (79, 83, 89, 97, 101, 103, 107, 109, 113)

def replace_once(source, pattern, replacement):
    result, count = re.subn(pattern, replacement, source, flags=re.M)
    if count != 1:
        raise ValueError("unexpected local renderer template: " + pattern)
    return result

def template(path, source=None, **bindings):
    scope = {"__name__": "prefix127_text_template", **bindings}
    exec(compile(source if source is not None else path.read_text(), path.name, "exec"), scope)
    return scope

def render_aux(kind, primes, values):
    path = WORK / f"cpu_eight_final/{kind}/render.py"
    text = replace_once(path.read_text(), r"^    tables = .*\n    for d in reversed\(ds\[:-1\]\):\n        tables\[d\] = .*",
                        '    tables = {d: values[f"{group}/Data", f"at{d}"] for d in ds}')
    text = replace_once(text, r"^    early = .*", '    early = values[f"{group}/Data", "early"][0]')
    text = replace_once(text, r"^    inv = .*", '    inv = values[f"{group}/Data", "multiplier"]')
    emit = template(path, text, values=values)["emit"]
    for p in primes:
        emit(p)

def render_fast(values):
    path = KERNEL / "generate.py"
    text = replace_once(path.read_text(), r"^assert os\.sched_getaffinity.*\n^assert subprocess\.check_output.*\n", "")
    text = replace_once(text, r"^    rr=rows.*\n    mask=.*\n    cols=.*\n    full=.*\n    raw=.*",
                        '    mask={d: values[f"C1/P{p}/Data", f"row{d}"] for d in (p,2*p,4*p,D)}\n'
                        '    cols=values[f"C1/P{p}/Data","col"]; raw=values[f"C1/P{p}/Data","raw"]')
    model = types.ModuleType("generate")
    model.__dict__.update(template(path, text, values=values))
    sys.modules["generate"] = model
    path = KERNEL / "gen_reader.py"
    text = replace_once(path.read_text(), r"^    co=\[\]\n    for k in range\(p\):\n        co.append.*",
                        '    co=values[f"C1/P{p}/Reader","factor"]')
    read = template(path, text, values=values)["reader"]
    render = template(KERNEL / "fastrender.py")["render"]
    os.environ["C1_MEASUREMENTS"] = str(KERNEL / "inputs")
    os.environ["C1_CORE_ONLY"] = "1"
    for p in FAST:
        model.data(p)
        w = p//2
        bad = values[f"C1/P{p}/CubeData", "raw3"]
        body = f'def raw3 (x : Nat) := {model.lookup(bad)}\ndef neg3 := negThree {w} {w+1} raw3\n'
        body += f'theorem neg3_ok : ThreeOK {w} (mask {p}) neg3 := negThree_ok (col:=col) (by decide +kernel) (by decide +kernel)\n'
        model.write(p, "CubeData", [f"C1.P{p}.Data", "C1.Triple"], body)
        read(p)
        render(p)

def render_127(scratch):
    for name in ("inputs/127/root.tsv", "inputs/127/nodes.tsv", "logs/p127/literals.tsv", "logs/p127/replay.tsv", "logs/common-replay.tsv"):
        target = scratch / name
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(KERNEL / name, target)
    for name in ("Arithmetic", "Columns", "Pair", "Tree", "Triple"):
        target = scratch / f"C1/{name}.lean"
        target.parent.mkdir(exist_ok=True)
        shutil.copyfile(KERNEL / f"C1/{name}.lean", target)
    runpy.run_path(str(KERNEL / "restore127.py"), run_name="__main__")

def reconstruct(dest):
    values = defaultdict(list)
    with (FINAL / "literals.tsv").open() as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            table = values[row["module"], row["table"]]
            if int(row["index"]) != len(table):
                raise ValueError("unordered measured table")
            table.append(int(row["value"], 0))
    with (FINAL / "closure.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        scratch = Path(tmp)
        previous = Path.cwd()
        try:
            os.chdir(scratch)
            render_aux("extra", (13, 23, 29, 41), values)
            render_aux("guard", (11, 19), values)
            render_fast(values)
            render_127(scratch)
        finally:
            os.chdir(previous)
        for row in rows:
            name = row["module"].replace(".", "/") + ".lean"
            candidate = WORK / row["workspace_path"]
            if row["origin"] == "addendum":
                candidate = WORK / "joint_supplement/addendum" / name
            if not candidate.is_file() or sha(candidate) != row["sha256"]:
                candidate = scratch / ("p127-freeze" if name.startswith("C1/P127/") else "") / name
            if not candidate.is_file() or sha(candidate) != row["sha256"]:
                raise ValueError("unavailable exact source " + row["module"])
            row["workspace_path"] = candidate.relative_to(WORK).as_posix()
        manifest = scratch / "closure.tsv"
        with manifest.open("w") as stream:
            writer = csv.DictWriter(stream, fieldnames=list(rows[0]), delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
        assemble(dest, HEAD, manifest, False, True)
    wanted = "3f32bb3ab140825feff305bfb2189f809efc30b52d784b16ce0f5e811ede37b9"
    if sha(dest / "sources.sha256") != wanted:
        raise ValueError("local source ledger differs from the EPYC staging ledger")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dest", type=Path)
    reconstruct(parser.parse_args().dest.resolve())
