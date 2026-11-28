# Eight lonely runners in Lean 4

Given seven positive integer speeds, there is a real time when all seven moving runners are at least (1/8) of a lap from a stationary runner. Speeds may repeat and the threshold is inclusive. Matthieu Rosenfeld proved the eight-runner case in 2025. This repository provides a Lean 4.36.0 formalization, finite certificates, and kernel replay records. [Rosenfeld, *The lonely runner conjecture holds for eight runners*](https://arxiv.org/abs/2509.14111) · [Proof guide](PROOF.md)

## Statements

```lean
theorem LonelyRunner.eight_unconditional (v : Fin 7 → ℕ+) :
    ∃ t : ℝ, ∀ i, 1 / 8 ≤ LonelyRunner.Gap (t * ((v i : ℕ) : ℝ))

theorem LonelyRunner.eight_strict_gap_impossible {d : ℝ} (hd : 1 / 8 < d) :
    ¬ ∃ t : ℝ, ∀ i : Fin 7, d ≤ LonelyRunner.Gap (t * ((i.val + 1 : ℕ) : ℝ))

theorem LonelyRunnerConjecture.rosenfeld_eight_runners : LonelyRunnerConjecture.LRC 7
```

`Gap` is the norm on the unit additive circle. Its lower bound is equivalent to the same lower bound on the distance to every integer. The second theorem proves sharpness using speeds 1 through 7. [Distance](LonelyRunner/Core.lean) · [Existence](Eight.lean) · [Sharpness](EightSpec.lean)

Prove2Me quantifies over a `Finset ℕ` of cardinality seven with positive elements. Its distance is the minimum of the fractional part and one minus the fractional part. The bridge enumerates the set by `Fin 7` and proves equality with `Gap`. The definition module and bridge were checked separately on Lean 4.36.0. The platform lists Lean 4.33.1 and Mathlib `0df444a`. Replay on that platform version remains untested. [Bridge](Prove2MeBridge.lean) · [Platform definitions](https://prove2.me/theorems/fc557e40-56fd-4a42-b939-6d6e7dc7181f) · [Platform target](https://prove2.me/theorems/199c7cee-b7b5-439c-b171-4855f5bdea5e)

## Verification

The verification host had one AMD EPYC 7513 socket, 32 physical cores, 64 hardware threads, and 98,804,584 KiB of RAM. It ran Ubuntu 24.04.4 LTS, Linux 7.0.0-42-generic, and Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. GNU time reported the following measurements. Maximum RSS is the largest individual process value reported by GNU time. Concurrent replay requires additional memory.

| Operation | Wall time | User CPU (s) | System CPU (s) | Maximum RSS (KiB) | Exit |
|---|---:|---:|---:|---:|---:|
| Clean build of 728 source modules | 34:14.95 | 14,506.78 | 1,601.40 | 16,126,028 | 0 |
| Exact-name kernel replay of all 728 | 27:16.60 | 8,588.17 | 4,153.69 | 15,678,920 | 0 |
| Public module `Eight`, within that replay | 0:08.03 | 1.71 | 5.56 | 6,427,204 | 0 |
| Prove2Me definition module replay | 0:06.79 | 1.42 | 5.35 | 6,301,696 | 0 |
| `Prove2MeBridge` build | 0:02.95 | 1.89 | 1.08 | 6,913,420 | 0 |
| `Prove2MeBridge` exact-name replay | 0:06.85 | 1.44 | 5.39 | 6,436,780 | 0 |

The clean build peaked at **15.38 GiB**. Raising the gap to `1/7` and allowing zero speeds each caused the public theorem's build to exit **1**. Restoring the original source after each mutation gave build and exact-replay exits of **0**. [Per-module timings](release-assets/replay.tsv) · [Mutation receipts](evidence/independent-negative/) · [Bridge timings](evidence/bridge/metrics.tsv)

```text
'LonelyRunner.eight_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunnerConjecture.rosenfeld_eight_runners' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce on Linux

Use a fresh clone of the release tag with elan, Python 3.11 or newer, and GNU time. These commands first reproduce the 728-module build using its frozen Lake configuration, then build the two additional modules. The original replay used ten workers on the EPYC. Decrease the xargs parallelism on hosts with less RAM.

```sh
git clone --branch v1.0.0 https://github.com/Hallllllll/lonely-runner-eight-lean4.git
cd lonely-runner-eight-lean4
set -eu
python3 -B scripts/check_release.py
mkdir -p replay-local
export LEAN_NUM_THREADS=10
cp release-assets/frozen/lakefile.toml lakefile.toml
lake exe cache get
/usr/bin/time -v -o replay-local/build.time lake build > replay-local/build.log 2>&1
(
  export LEAN_PATH="$(lake env printenv LEAN_PATH)"
  /usr/bin/time -v -o replay-local/all-replays.time \
    xargs -P 10 -n 1 sh -ec '
      module=$1
      /usr/bin/time -v -o "replay-local/$module.time" leanchecker --verbose "$module" > "replay-local/$module.log" 2>&1
      test "$(cat "replay-local/$module.log")" = "replaying $module"
    ' sh < exact-modules.txt
)
git restore --source=v1.0.0 -- lakefile.toml
lake build +Prove2MeBridge:olean
for module in Definitions.Def_LonelyRunnerConjecture_Defs Prove2MeBridge; do
  lake env leanchecker --verbose "$module"
done
```

GitHub Actions runs the lightweight source, toolchain and checksum audit. The release assets include the 728-module replay table, a separate table of twenty prime-gate heads, and their SHA-256 checksums. Thirteen of those heads occur in the public theorem's dependency graph. Seven were verified separately. After downloading the three assets into one directory, run `sha256sum -c SHA256SUMS` there. [CI workflow](.github/workflows/audit.yml) · [Gate table](release-assets/twenty-heads.tsv)

## Attribution and licensing

The formalization and its audit used multiple AI models. GPT-6.2 Astra coordinated proof integration and verification, GPT-6.2 Sol worked on certificate data, packaging and adversarial review, and DeepSeek V4.1 Flash 1017 worked on finite searches and certificate generation. The recorded acceptance evidence comes from Lean's kernel and stock `leanchecker`. The proof uses Mathlib and credited upstream formalizations for lower-dimensional results. The project provides component-specific licenses and upstream revision records. [Component notices](NOTICE) · [Upstream records](research07-upstream.tsv) · [Citation metadata](CITATION.cff)

The Zenodo archive for v1.0.0 has DOI [10.5281/zenodo.24621366](https://doi.org/10.5281/zenodo.24621366).
