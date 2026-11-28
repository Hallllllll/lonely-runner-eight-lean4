# Lonely Runner for eight runners

`Eight` is the public entry point. Its statement gives a simultaneous gap of at least 1/8 for seven positive integer speeds and a stationary runner. `EightSpec` also gives sharpness for consecutive speeds 1 through 7.

This build uses the prefix-127 completion. The original campaign contributes the 20 primes from 31 through 127. Six auxiliary certificates cover 11, 13, 19, 23, 29 and 41. The exact source ledger records the module set selected by following imports from `Eight`, `BaseFour`, `BaseFive` and `SixBase`.

## Verify and build

Use Lean 4.36.0 and the Mathlib revisions in `lake-manifest.json`. From a fresh extraction on Linux:

```sh
set -eu
export LC_ALL=C LEAN_NUM_THREADS=2
sha256sum -c MANIFEST.sha256
mkdir -p replay-local
/usr/bin/time -v -o replay-local/build.time lake build >replay-local/build.log 2>&1
while IFS= read -r module; do
    /usr/bin/time -v -o "replay-local/$module.time" \
        lake env leanchecker --verbose "$module" >"replay-local/$module.log" 2>&1
    test "$(cat "replay-local/$module.log")" = "replaying $module"
done < exact-modules.txt
sha256sum -c sources.sha256
```

The certificate sources are embedded. The measured original-campaign tables and reconstruction scripts are available for review. Use `python3 reconstruct/check_measurements.py measurements/seven` to check those tables independently. The auxiliary proofs are replayed as Lean modules.

The campaign imports `Campaign.P73.Seal` and uses the C1 grids for
79, 83, 89, 97, 101, 103, 107, 109, 113 and 127. Original campaign
measurements through 73 are under `measurements/seven`; the C1 input
tables and cube measurements are under `measurements/c1`.

Read [PROOF.md](PROOF.md) for the mathematical dependency chain. The
frozen Lean source ledger is shared by the EPYC acceptance project and the
local review project. The review project was reconstructed from local
source templates and numeric tables and checked against all 728 exact
source digests. Building the archive requires no remote source transfer
or Lean build on the packaging machine.

The accompanying reconstruction provenance records the source inventory,
ordered lookup values, text formatter, and the producer templates used
by the formatter. The formatter consumes recorded lookup values and
branch rows. It does not run Lean or search for a certificate.
