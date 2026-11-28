"""Export ordered numeric lookup values from the frozen source project on EPYC."""
import csv
from pathlib import Path
import re
import sys

project = Path(sys.argv[1])
writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
writer.writerow(("module", "table", "index", "value"))
for prefix, primes in (("ExtraP", (13, 23, 29, 41)), ("GuardP", (11, 19)),
                       ("C1/P", (79, 83, 89, 97, 101, 103, 107, 109, 113))):
    for p in primes:
        group = f"{prefix}{p}"
        kernel = prefix == "C1/P"
        for stem in (("Data", "CubeData", "Reader") if kernel else ("Data",)):
            module = f"{group}/{stem}"
            source = (project / f"{module}.lean").read_text()
            early = re.search(r"^def early : ℕ := ([0-9]+)$", source, re.M)
            if early:
                writer.writerow((module, "early", 0, early[1]))
            for m in re.finditer(r"^def (\w+) \(x : [^\n]+? :=\s*([^\n]+)", source, re.M):
                values = re.findall(r"\(nat_lit (0x[0-9a-f]+|[0-9]+)\)", m[2])
                if not values:
                    continue
                for i, value in enumerate(values):
                    writer.writerow((module, m[1], i, value))
