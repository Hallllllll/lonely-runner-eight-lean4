"""Pin approved publication modules and refresh the release checksum list."""
import argparse
import hashlib
import json
import re

from check_release import (
    FROZEN_OVERRIDES, PUBLICATION_MODULES, ROOT, V10_PUBLICATION, V11_DOCS,
    V11_EVIDENCE, main, read, release_files, require,
)

ASSETS = (
    ".gitattributes", ".github/workflows/audit.yml", ".gitignore",
    "CITATION.cff", "LICENSE", "MANIFEST.sha256", *V11_DOCS,
    "exact-modules.txt", "lake-manifest.json", "lakefile.toml", "lean-toolchain",
    "measurements.sha256", "provenance.sha256", "publication-sources.sha256",
    *FROZEN_OVERRIDES.values(),
    *(V10_PUBLICATION + f for f in ("CITATION.cff", "publication.sha256", "publication-sources.sha256")),
    "release-assets/replay.tsv", "release-assets/twenty-heads.tsv", "release-assets/SHA256SUMS",
    "scripts/check_release.py", "scripts/pin_publication.py", "scripts/source_closure.py", "sources.sha256",
)

def write_pins(destination, names, directory=""):
    rows = [f"{hashlib.sha256(read(directory + name)).hexdigest()}  {name}\n" for name in sorted(names)]
    (ROOT / destination).write_text("".join(rows))

def pin(modules):
    require(len(modules) == len(set(modules)), "duplicate publication module")
    require(all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*", m)
                for m in modules), "invalid Lean module name")
    frozen = read("release-assets/frozen/lakefile.toml").decode()
    match = re.search(r"^roots = (\[.*\])$", frozen, re.M)
    require(match is not None, "frozen Lake roots not found")
    roots = json.loads(match[1])
    require(not set(modules) & set(roots), "publication module already a frozen root")
    names = [m.replace(".", "/") + ".lean" for m in modules]
    require(set(names) == PUBLICATION_MODULES, "expected the two bridge modules and LonelyRunner.RealSpeeds")
    evidence = []
    available = release_files()
    for prefix in V11_EVIDENCE:
        members = sorted(name for name in available if name.startswith(prefix))
        require(members, f"v1.1 evidence unavailable: {prefix}")
        evidence.extend(members)
    for name in (*ASSETS, *names, *evidence):
        read(name)
    main(preflight=True)
    write_pins("publication-sources.sha256", names)
    updated = frozen[:match.start(1)] + json.dumps(roots + modules) + frozen[match.end(1):]
    (ROOT / "lakefile.toml").write_text(updated)
    write_pins("release-assets/SHA256SUMS", ("replay.tsv", "twenty-heads.tsv"), "release-assets/")
    receipts = [path.relative_to(ROOT).as_posix() for path in (ROOT / "evidence/bridge").iterdir()]
    write_pins("publication.sha256", (*ASSETS, *names, *receipts, *evidence))
    main()

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", nargs="+", help="approved Lean module name")
    pin(parser.parse_args().module)
