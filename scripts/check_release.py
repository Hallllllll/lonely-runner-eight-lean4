"""Check the frozen proof, publication modules, and release evidence."""
import argparse
import csv
import difflib
import hashlib
import json
import os
import subprocess
from pathlib import Path, PurePosixPath
import re
import runpy
import tomllib
from source_closure import imports, reports

ROOT = Path(__file__).resolve().parent.parent
FROZEN_OVERRIDES = {
    "README.md": "release-assets/frozen/README.md",
    "PROOF.md": "release-assets/frozen/PROOF.md",
    "lakefile.toml": "release-assets/frozen/lakefile.toml",
}
BRIDGE_MODULES = {
    "Definitions/Def_LonelyRunnerConjecture_Defs.lean",
    "Prove2MeBridge.lean",
}
REAL_SPEEDS_SOURCE = "LonelyRunner/RealSpeeds.lean"
PUBLICATION_MODULES = BRIDGE_MODULES | {REAL_SPEEDS_SOURCE}
V11_DOCS = {"README.md", "PROOF.md", "NOTICE", "AUDIT_V11.md"}
V11_EVIDENCE = ("evidence/v11/fresh/", "evidence/v11/mutations/")
V10_PUBLICATION = "release-assets/frozen/60f1b6a/"
TIMING_TABLES = {"replay.tsv", "twenty-heads.tsv"}
FROZEN_MANIFEST_SHA = "5ccb7f889a41acd9be00c74759a349b653d5ed3e5b892ec83da5d8907248cd87"
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BRIDGE_METRIC_KEYS = {"wall": "Elapsed (wall clock) time (h:mm:ss or m:ss)",
                      "user_s": "User time (seconds)", "system_s": "System time (seconds)",
                      "peak_KiB": "Maximum resident set size (kbytes)", "exit": "Exit status"}
FRESH_MODULES = ("Eight", "LonelyRunner.RealSpeeds", "Prove2MeBridge")
LAKE_MANIFEST_WARNING = (
    "warning: manifest out of date: git revision of dependency 'mathlib' changed; "
    "use `lake update mathlib` to update it"
)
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
        names = subprocess.check_output(
            ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z"], cwd=ROOT
        ).decode()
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

def table(name, columns):
    reader = csv.DictReader(read(name).decode().splitlines(), delimiter="\t")
    require(reader.fieldnames == list(columns), f"wrong TSV header: {name}")
    rows = list(reader)
    require(all(None not in row and None not in row.values() for row in rows), f"malformed TSV: {name}")
    return rows

def check_environment(packages):
    name = "evidence/v11/fresh/environment.tsv"
    rows = table(name, ("item", "value"))
    observed = {row["item"]: row["value"] for row in rows}
    require(len(observed) == len(rows), "duplicate environment item")
    metadata = {"lean", "Model name", "Socket(s)", "Core(s) per socket",
                "Thread(s) per core", "CPU(s)", "OS", "kernel", "memtotal"}
    expected = {package["name"]: package["rev"] for package in packages}
    require(len(expected) == len(packages) and not expected.keys() & metadata
            and all(re.fullmatch("[a-f0-9]{40}", rev) for rev in expected.values()),
            "invalid resolved dependency roster")
    require(metadata <= observed.keys() and
            {key: value for key, value in observed.items() if key not in metadata} == expected,
            "environment dependency revisions differ from lake-manifest.json")
    print(f"Verified {len(expected)} resolved dependency revisions.")

def check_entry_hashes(sources):
    rows = table("evidence/v11/fresh/entry-hashes.tsv", ("module", "source_sha256", "olean_sha256"))
    entries = set(FRESH_MODULES) | {"Definitions.Def_LonelyRunnerConjecture_Defs"}
    require(len(rows) == len(entries) and {row["module"] for row in rows} == entries,
            "wrong entry hash roster")
    for row in rows:
        path = row["module"].replace(".", "/") + ".lean"
        actual = hashlib.sha256(read(path)).hexdigest()
        require(row["source_sha256"] == actual == sources.get(path), f"entry source hash mismatch: {path}")
        require(re.fullmatch("[a-f0-9]{64}", row["olean_sha256"]), f"invalid entry object hash: {path}")
    print(f"Verified {len(entries)} entry source hashes against the Lean files.")

def timed(stem, status, commands):
    metrics = dict(line.strip().split(": ", 1) for line in read(stem + ".time").decode().splitlines()
                   if ": " in line)
    require(read(stem + ".exit").strip() == status.encode()
            and metrics.get("Exit status") == status
            and metrics.get("Command being timed") in {f'"{cmd}"' for cmd in commands},
            f"unexpected timed command or exit status: {stem}")
    return metrics, read(stem + ".log").decode()

def check_mutations():
    base = "evidence/v11/mutations/"
    cases = {
        "missing-cover-branch": ("Cover37Cases.lean", "22:101", "unsolved goals"),
        "leaf-bit-flip": ("Cover43Tables.lean", "26:2", "Tactic `decide` proved that the proposition"),
    }
    phases = {"mutant": "1", "restored": "0"}
    columns = ("control", "phase", "source_file", "source_sha256", "lake_exit",
               "wall", "peak_KiB", "error_line_column", "diagnostic")
    rows = table(base + "verdicts.tsv", columns)
    verdicts = {(r["control"], r["phase"]): r for r in rows}
    require(len(rows) == 4 and verdicts.keys() == {(c, p) for c in cases for p in phases},
            "wrong mutation verdict roster")
    for case, (source, location, diagnostic) in cases.items():
        prefix = base + case + "/"
        original = read(source).decode()
        if case == "missing-cover-branch":
            mutant, matches = re.subn(r"\n^theorem branch2 : .*\n +\d+ = true := by decide\n",
                                      "", original, flags=re.M)
            require(matches == 1 and mutant.count("[branch2,branch11,") == 1,
                    "missing mutation target for cover branch")
            mutant = mutant.replace("[branch2,branch11,", "[branch11,")
            residual = "341611615278671839456373218877779214336"
        else:
            data, separator, tail = original.partition("\ndef mask86")
            leaves = list(re.finditer(r"\(nat_lit \d+\)", data))
            leaf = leaves[5]
            require(separator and leaf[0] == "(nat_lit 0)", "missing residue-zero leaf target")
            mutant = data[:leaf.start()] + "(nat_lit 1)" + data[leaf.end():] + separator + tail
            residual = "is false"
        digests = {phase: hashlib.sha256(text.encode()).hexdigest()
                   for phase, text in (("frozen", original), ("mutant", mutant), ("restored", original))}
        hashes = table(prefix + "sources.tsv", ("phase", "sha256", "file"))
        require(len(hashes) == 3 and {r["phase"]: r["sha256"] for r in hashes} == digests
                and all(r["file"] == source for r in hashes), f"wrong mutation source hashes: {case}")
        diff = "".join(difflib.unified_diff(original.splitlines(keepends=True), mutant.splitlines(keepends=True),
                                           fromfile=source, tofile=source, n=0))
        require(read(prefix + "mutation.diff").decode() == diff, f"wrong source diff: {case}")
        for phase, status in phases.items():
            row = verdicts[case, phase]
            command = f"lake build +{source[:-5]}"
            metrics, log = timed(prefix + phase, status, {command, "<toolchain>/" + command})
            require((row["source_file"], row["source_sha256"], row["lake_exit"],
                     row["wall"], row["peak_KiB"]) ==
                    (source, digests[phase], status, metrics[BRIDGE_METRIC_KEYS["wall"]],
                     metrics[BRIDGE_METRIC_KEYS["peak_KiB"]]), f"wrong mutation verdict: {case} {phase}")
            errors = [line for line in log.splitlines() if line.startswith("error:")]
            if phase == "mutant":
                require(row["error_line_column"] == location and row["diagnostic"] == diagnostic
                        and errors == [f"error: {source}:{location}: {diagnostic}", "error: build failed"]
                        and residual in log, f"wrong mutation diagnostic: {case}")
            else:
                require(not errors and not row["error_line_column"]
                        and row["diagnostic"] == "Build completed successfully"
                        and re.search(r"^Build completed successfully(?: \(\d+ jobs?\))?\.$", log, re.M),
                        f"failed restoration: {case}")
    print("Verified four mutation receipts: two expected failures and two byte restorations.")

def check_fresh():
    base = "evidence/v11/fresh/"
    rows = table(base + "metrics.tsv", ("module", "stage", *BRIDGE_METRIC_KEYS))
    expected = {("entries", "build"), *((module, "fresh") for module in FRESH_MODULES)}
    require(len(rows) == 4 and {(r["module"], r["stage"]) for r in rows} == expected,
            "wrong v1.1 fresh metrics roster")
    for row in rows:
        module, stage, status = row["module"], row["stage"], row["exit"]
        if stage == "build":
            require(status == "0", "v1.1 clean build failed")
            stem = "build"
            command = "lake build " + " ".join(f"+{name}:olean" for name in FRESH_MODULES)
        else:
            require(status == "0", f"stock fresh replay failed: {module} (exit {status})")
            stem = module
            command = f"lake env leanchecker --fresh --verbose {module}"
        metrics, log = timed(base + stem, "0", {command})
        require(all(row[k] == metrics[v] for k, v in BRIDGE_METRIC_KEYS.items()),
                f"fresh timing table differs from GNU time: {stem}")
        if stage == "build":
            require(re.search(r"^Build completed successfully(?: \(\d+ jobs?\))?\.$", log, re.M),
                    "clean build receipt lacks success diagnostic")
        else:
            replay = f"replaying {module} with --fresh"
            require(log.splitlines() in ([replay], [LAKE_MANIFEST_WARNING, replay]),
                    f"wrong stock fresh replay output: {module}")
    check_axioms(base + "axioms.log", {"LonelyRunner.eight_unconditional",
                                      "LonelyRunner.eight_real_speeds",
                                      "LonelyRunnerConjecture.rosenfeld_eight_runners"})
    print("Verified v1.1 clean build and three stock fresh replay receipts. All exited zero.")

def main(preflight=False):
    assets = {} if preflight else verify("publication.sha256")
    timing = verify("release-assets/SHA256SUMS", {name: "release-assets/" + name for name in TIMING_TABLES})
    require(timing.keys() == TIMING_TABLES and (preflight or
            all(assets.get("release-assets/" + name) == digest for name, digest in timing.items())),
            "timing asset checksums differ from publication pins")
    if not preflight:
        require({"release-assets/replay.tsv", "release-assets/twenty-heads.tsv", "MANIFEST.sha256",
                 "sources.sha256", "lakefile.toml", "publication-sources.sha256",
                 *V11_DOCS, *FROZEN_OVERRIDES.values(),
                 *(V10_PUBLICATION + f for f in ("CITATION.cff", "publication.sha256",
                                                   "publication-sources.sha256"))} <= assets.keys(),
                "release-asset checksums lack a required pin")
    require(hashlib.sha256(read("MANIFEST.sha256")).hexdigest() == FROZEN_MANIFEST_SHA,
            "frozen manifest changed")
    frozen = verify("MANIFEST.sha256", FROZEN_OVERRIDES)
    sources = verify("sources.sha256")
    require(len(sources) == 728 and all(path.endswith(".lean") and frozen.get(path) == digest
                                       for path, digest in sources.items()), "wrong frozen Lean source set")
    bridge = verify(V10_PUBLICATION + "publication-sources.sha256")
    require(bridge.keys() == BRIDGE_MODULES, "invalid v1.0 bridge source set")
    if preflight:
        extra = bridge
    else:
        extra = verify("publication-sources.sha256")
        require(extra.keys() == PUBLICATION_MODULES and not sources.keys() & extra.keys()
                and all(assets.get(name) == digest for name, digest in extra.items())
                and all(extra.get(name) == digest for name, digest in bridge.items()),
                "invalid publication Lean source set")
        bridge_evidence(bridge, assets)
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
    require(roots == {path[:-5].replace("/", ".") for path in sources.keys() | PUBLICATION_MODULES},
            "default Lake roots differ from the pinned module roster")
    names = release_files()
    present = {name for name in names if name.endswith(".lean")}
    expected_sources = sources.keys() | extra.keys()
    require(present == expected_sources or (preflight and present == expected_sources | {REAL_SPEEDS_SOURCE}),
            "unexpected Lean source set")
    if not preflight:
        for prefix in V11_EVIDENCE:
            names_in_scope = {name for name in names if name.startswith(prefix)}
            require(names_in_scope and names_in_scope == {name for name in assets if name.startswith(prefix)},
                    f"incomplete v1.1 evidence pins: {prefix}")
    if not preflight or "evidence/v11/mutations/verdicts.tsv" in names:
        check_mutations()
    if not preflight or "evidence/v11/fresh/metrics.tsv" in names:
        check_fresh()
        check_environment(lock["packages"])
        check_entry_hashes(sources | (verify("publication-sources.sha256") if preflight else extra))
    strip_comments = runpy.run_path(str(ROOT / "provenance/inventory.py"))["code"]
    graph = {}
    for name in sorted(names):
        require(".lake" not in PurePosixPath(name).parts and not name.endswith((".tar.gz", ".zip")),
                f"build cache or archive in publication: {name}")
        data = read(name)
        require(not EXTRA_PRIVATE.search(data) and not PRIVATE_MARKER.search(data.decode()),
                f"private marker in {name}")
        if name in present:
            code = strip_comments(data.decode())
            lexical = re.sub(r'"(?:[^"\\]|\\.)*"', " ", code)
            require(not PROOF_ESCAPE.search(lexical), f"proof escape marker in {name}")
            graph[name[:-5].replace("/", ".")] = imports(code)
    if not preflight or "evidence/v11/mutations/source-closure.tsv" in names:
        pins = sources | (verify("publication-sources.sha256") if preflight else extra)
        local, tables = reports(pins, graph)
        require(local["Eight"] == {name[:-5].replace("/", ".") for name in sources},
                "Eight closure differs from the frozen source manifest")
        for name, contents in tables.items():
            require(read(name) == contents, f"stale import table: {name}")
        print("Verified import closures: " + ", ".join(f"{head}={len(modules)}" for head, modules in local.items())
              + f"; union={len(set.union(*local.values()))}.")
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
    if preflight:
        print(f"Preflight passed for {len(sources)} frozen Lean sources, Lake roots, and release hygiene."
              " Final publication and v1.1 evidence pins were not checked.")
    else:
        print(f"Verified {len(sources)} frozen Lean sources, {len(extra)} publication Lean sources,"
              " and release evidence pins.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true", help="check an incomplete v1.1 working tree")
    main(preflight=parser.parse_args().preflight)
