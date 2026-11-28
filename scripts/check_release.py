"""Check the frozen proof, publication modules, and release evidence."""
import csv
import hashlib
import json
import os
import subprocess
from pathlib import Path, PurePosixPath
import re
import runpy
import tomllib

ROOT = Path(__file__).resolve().parent.parent
FROZEN_OVERRIDES = {
    "README.md": "release-assets/frozen/README.md",
    "lakefile.toml": "release-assets/frozen/lakefile.toml",
}
PUBLICATION_MODULES = {
    "Definitions/Def_LonelyRunnerConjecture_Defs.lean",
    "Prove2MeBridge.lean",
}
TIMING_TABLES = {"replay.tsv", "twenty-heads.tsv"}
FROZEN_MANIFEST_SHA = "5ccb7f889a41acd9be00c74759a349b653d5ed3e5b892ec83da5d8907248cd87"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BRIDGE_METRIC_KEYS = {"wall": "Elapsed (wall clock) time (h:mm:ss or m:ss)",
                      "user_s": "User time (seconds)", "system_s": "System time (seconds)",
                      "peak_KiB": "Maximum resident set size (kbytes)", "exit": "Exit status"}
PROOF_ESCAPE = re.compile(
    r"\b(?:sorry|admit|axiom|unsafe|native_decide|ofReduceBool|sorryAx|mkSorry|"
    r"skipKernelTC|trustLevel|addDeclWithoutChecking|implemented_by)\b"
)
PRIVATE_MARKER = re.compile(
    r"(?i)(?:/" + r"(?:tmp|root|Users|home)/|\blr-" + r"(?:gpu-)?control|"
    r"\b(?:192[.]168|10[.]\d+|172[.](?:1[6-9]|2\d|3[01]))[.]\d+[.]\d+\b|"
    r"BEGIN [A-Z ]*" + r"PRIVATE KEY|\b(?:gh[pousr]" + r"_|github" + r"_pat_|sk" + r"-proj-)[A-Za-z0-9_]{16,})"
)

EXTRA_PRIVATE = re.compile(
    rb"[.]codex|root" + rb"@|192[.]168[.]|[{][{]SECRET_|"
    rb"(?:ssh-(?:rsa|ed25519)|ecdsa-sha2-[^ ]+) [A-Za-z0-9+/]{24,}|"
    rb"BEGIN [A-Z0-9 ]*(?:PUBLIC|PRIVATE) KEY", re.I
)

def release_files():
    if (ROOT / ".git").exists():
        names = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode()
        return set(filter(None, names.split("\0")))
    names = set()
    for directory, folders, files in os.walk(ROOT):
        folders[:] = [d for d in folders if d not in {".git", ".lake", "__pycache__", "replay-local"}]
        names.update((Path(directory) / f).relative_to(ROOT).as_posix() for f in files)
    return names

def require(condition, message):
    if not condition:
        raise ValueError(message)

def read(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and path.as_posix() == name and ".." not in path.parts,
            f"invalid manifest path {name}")
    target = ROOT / name
    require(target.is_file() and target.resolve().is_relative_to(ROOT) and
            not any(parent.is_symlink() for parent in (target, *target.parents) if parent != ROOT),
            f"invalid manifest member {name}")
    return target.read_bytes()

def verify(ledger, overrides=None):
    entries = {}
    for line in read(ledger).decode().splitlines():
        match = re.fullmatch(r"([0-9a-f]{64})  (.+)", line)
        require(match is not None, f"invalid checksum line in {ledger}")
        digest, name = match.groups()
        require(name not in entries, f"duplicate checksum for {name}")
        contents = read((overrides or {}).get(name, name))
        require(hashlib.sha256(contents).hexdigest() == digest, f"checksum mismatch for {name}")
        entries[name] = digest
    require(entries, f"empty manifest {ledger}")
    return entries

def bridge_evidence(extra, assets):
    base = "evidence/bridge/"
    modules = {name[:-5].replace("/", "."): name for name in extra}
    receipt_names = {base + f"{module}.{stage}.{suffix}" for module in modules
                     for stage in ("build", "replay") for suffix in ("log", "time", "exit")}
    receipt_names |= {base + name for name in ("metrics.tsv", "sources.sha256", "verify.exit")}
    require({p.relative_to(ROOT).as_posix() for p in (ROOT / base).iterdir()} == receipt_names
            and receipt_names <= assets.keys(), "incomplete bridge evidence pins")
    require(verify(base + "sources.sha256") == extra and read(base + "verify.exit").strip() == b"0",
            "bridge evidence does not bind the publication sources")
    rows = list(csv.DictReader(read(base + "metrics.tsv").decode().splitlines(), delimiter="\t"))
    require(len(rows) == 4 and {(r["module"], r["stage"]) for r in rows} ==
            {(module, stage) for module in modules for stage in ("build", "replay")},
            "bridge timing table has the wrong module/stage set")
    for row in rows:
        module, stage = row["module"], row["stage"]
        stem = base + f"{module}.{stage}"
        time = dict(line.strip().split(": ", 1) for line in read(stem + ".time").decode().splitlines()
                    if ": " in line)
        require(row["exit"] == "0" and read(stem + ".exit").strip() == b"0" and
                all(row[k] == time[v] for k, v in BRIDGE_METRIC_KEYS.items()),
                f"bridge timing or status mismatch: {module} {stage}")
        if stage == "replay":
            require(time["Command being timed"] == f'"leanchecker --verbose {module}"' and
                    read(stem + ".log").decode().splitlines() == [f"replaying {module}"],
                    f"wrong exact bridge replay: {module}")
        else:
            source = modules[module]
            require(time["Command being timed"] == f'"lean -o {source[:-5]}.olean {source}"',
                    f"wrong bridge build command: {module}")
    check_axioms(base + "Prove2MeBridge.build.log", {"LonelyRunnerConjecture.rosenfeld_eight_runners"})

def check_axioms(log, expected):
    reports = re.findall(r"'([\w.]+)' depends on axioms: \[([^\]]+)\]", read(log).decode())
    found = {name for name, _ in reports}
    require(expected <= found and all({a.strip() for a in axioms.split(",")} <= STANDARD_AXIOMS
                                     for _, axioms in reports), f"invalid public axiom receipt: {log}")

def main():
    assets = verify("publication.sha256")
    timing = verify("release-assets/SHA256SUMS", {name: "release-assets/" + name for name in TIMING_TABLES})
    require(timing.keys() == TIMING_TABLES and
            all(assets.get("release-assets/" + name) == digest for name, digest in timing.items()),
            "timing asset checksums differ from publication pins")
    require({"release-assets/replay.tsv", "release-assets/twenty-heads.tsv", "MANIFEST.sha256",
             "sources.sha256", "lakefile.toml", "publication-sources.sha256"} <= assets.keys(),
            "release-asset checksums lack a required pin")
    require(assets.get("MANIFEST.sha256") == FROZEN_MANIFEST_SHA, "frozen manifest changed")
    frozen = verify("MANIFEST.sha256", FROZEN_OVERRIDES)
    sources = verify("sources.sha256")
    require(len(sources) == 728 and all(path.endswith(".lean") and frozen.get(path) == digest
                                       for path, digest in sources.items()), "wrong frozen Lean source set")
    extra = verify("publication-sources.sha256")
    require(extra.keys() == PUBLICATION_MODULES and not sources.keys() & extra.keys()
            and all(assets.get(name) == digest for name, digest in extra.items()),
            "invalid publication Lean source set")
    bridge_evidence(extra, assets)
    check_axioms("evidence/public/axioms.log",
                 {"LonelyRunner.eight_unconditional", "LonelyRunner.eight_strict_gap_impossible"})
    lake = tomllib.loads(read("lakefile.toml").decode())
    toolchain = read("lean-toolchain").decode().strip()
    require(toolchain == "leanprover/lean4:v4.36.0", "unexpected Lean toolchain")
    lock = json.loads(read("lake-manifest.json"))
    direct = {entry["name"]: entry for entry in lock["packages"] if not entry["inherited"]}
    require(set(direct) == {"mathlib"} and len(lake["require"]) == 1, "unexpected direct dependencies")
    dep, pinned = lake["require"][0], direct["mathlib"]
    require(dep["name"] == "mathlib" and dep["git"] == pinned["url"]
            and dep["rev"] == pinned["rev"] and re.fullmatch("[a-f0-9]{40}", dep["rev"])
            and pinned["inputRev"] == toolchain.split(":")[-1], "toolchain/Mathlib pin mismatch")
    targets = set(lake["defaultTargets"])
    roots = {name for lib in lake["lean_lib"] if lib["name"] in targets for name in lib["roots"]}
    require(roots == {path[:-5].replace("/", ".") for path in sources.keys() | extra.keys()},
            "default Lake roots differ from the pinned module roster")
    names = release_files()
    present = {name for name in names if name.endswith(".lean")}
    require(present == sources.keys() | extra.keys(), "unpinned Lean source present")
    strip_comments = runpy.run_path(str(ROOT / "provenance/inventory.py"))["code"]
    for name in sorted(names):
        require(".lake" not in PurePosixPath(name).parts and not name.endswith((".tar.gz", ".zip")),
                f"build cache or archive in publication: {name}")
        data = read(name)
        require(not EXTRA_PRIVATE.search(data) and not PRIVATE_MARKER.search(data.decode()),
                f"private marker in {name}")
        if name in present:
            lexical = re.sub(r'"(?:[^"\\]|\\.)*"', " ", strip_comments(data.decode()))
            require(not PROOF_ESCAPE.search(lexical), f"proof escape marker in {name}")
    exact = read("exact-modules.txt").decode().splitlines()
    expected = {name[:-5].replace("/", "."): digest for name, digest in sources.items()}
    require(sorted(exact) == sorted(expected), "exact module roster differs from source pins")
    replay = read("release-assets/replay.tsv")
    require(replay == read("evidence/replay.tsv"), "release replay differs from original evidence")
    rows = list(csv.DictReader(replay.decode().splitlines(), delimiter="\t"))
    require(len(rows) == len(expected)
            and {r["module"]: r["source_sha256"] for r in rows} == expected
            and all(r["exit"] == "0" for r in rows), "invalid exact replay evidence")
    heads = list(csv.DictReader(read("release-assets/twenty-heads.tsv").decode().splitlines(), delimiter="\t"))
    require(len(heads) == 20 and len({r["prime"] for r in heads}) == 20
            and all(r["exit"] == "0" for r in heads), "invalid twenty-head evidence")
    require(sum(row["scope"] == "release" for row in heads) == 13, "wrong release grid count")
    for row in heads:
        if row["scope"] == "release":
            require(expected.get(row["exact_module"]) == row["source_sha256"], "wrong release grid pin")
        else:
            require(row["scope"] == "independent" and row["exact_module"] not in expected,
                    "wrong independent grid scope")
    print(f"Verified {len(sources)} frozen Lean sources, {len(extra)} publication Lean sources, and both replay tables.")

if __name__ == "__main__":
    main()
