"""Regenerate the publication import inventory using pinned Lean source files."""
import argparse
import csv
import io
import re

CLOSURE = "evidence/v11/mutations/source-closure.tsv"
INVENTORY = "evidence/v11/mutations/source-inventory.tsv"
HEADS = ("Eight", "Prove2MeBridge", "LonelyRunner.RealSpeeds")
EXTERNAL = {"Init", "Lean", "Std", "Mathlib", "Aesop", "Batteries", "Qq",
            "ProofWidgets", "ImportGraph", "Plausible", "LeanSearchClient", "Cli"}
IMPORT_LINE = re.compile(r"^[ \t]*(?:(?:public|meta)[ \t]+)*import\b([^\n]*)", re.M)
IMPORT_BODY = re.compile(r"[ \t]+(?:all[ \t]+)?([\w']+(?:\.[\w']+)*)[ \t]*")
CLOSURE_HEADER = ("head", "local_modules", "external_import_boundaries")
INVENTORY_HEADER = ("module", "file", "sha256", "ledger", "direct_imports",
                    "reachable_from_review_heads")

def imports(source):
    """Read module names from comment-stripped Lean text."""
    modules = []
    for line in IMPORT_LINE.finditer(source):
        parsed = IMPORT_BODY.fullmatch(line[1])
        if parsed is None:
            raise ValueError(f"unsupported Lean import: {line[0]}")
        modules.append(parsed[1])
    return tuple(dict.fromkeys(modules))

def closure(head, graph):
    local, external = set(), set()
    pending = [head]
    while pending:
        name = pending.pop()
        if name in local:
            continue
        if name in graph:
            local.add(name)
            pending.extend(graph[name])
        elif name.partition(".")[0] in EXTERNAL:
            external.add(name)
        else:
            raise ValueError(f"unresolved local import: {name}")
    return local, external

def tsv(header, rows):
    stream = io.StringIO()
    writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return stream.getvalue().encode()

def reports(sources, graph):
    files = {path[:-5].replace("/", "."): path for path in sources}
    if files.keys() != graph.keys():
        raise ValueError("import graph differs from source manifest")
    rows = []
    local_sets = {}
    for head in HEADS:
        if head not in graph:
            raise ValueError(f"missing review head: {head}")
        local, external = closure(head, graph)
        local_sets[head] = local
        rows.append((head, len(local), " ".join(sorted(external))))
    union = set.union(*local_sets.values())
    if union != files.keys():
        raise ValueError("union of the three review closures differs from the source manifest")
    inventory = [(name, path, sources[path], "match", " ".join(graph[name]), "yes")
                 for name, path in sorted(files.items())]
    return local_sets, {CLOSURE: tsv(CLOSURE_HEADER, rows),
                        INVENTORY: tsv(INVENTORY_HEADER, inventory)}

def main():
    from check_release import ROOT, read, verify
    import runpy

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="write the two evidence tables")
    args = parser.parse_args()
    sources = verify("sources.sha256") | verify("publication-sources.sha256")
    strip_comments = runpy.run_path(str(ROOT / "provenance/inventory.py"))["code"]
    graph = {path[:-5].replace("/", "."): imports(strip_comments(read(path).decode()))
             for path in sources}
    local, tables = reports(sources, graph)
    for name, contents in tables.items():
        if args.write:
            (ROOT / name).write_bytes(contents)
        elif read(name) != contents:
            raise ValueError(f"stale import table: {name}")
    print(", ".join(f"{name}={len(members)}" for name, members in local.items())
          + f"; union={len(set.union(*local.values()))}")

if __name__ == "__main__":
    main()
