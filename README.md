# Eight lonely runners in Lean 4

Eight runners start together on a unit circle and move at distinct constant real velocities. Choose any runner. There is a time, which can depend on that runner, when each of the other seven is at least one eighth of a lap away. Matthieu Rosenfeld proved the eight-runner case in 2025. This repository formalizes it in Lean 4.36.0. The integer proof uses a modified cutoff and prime schedule, and the real-speed theorem derives the closed bound from the integer cases through seven speeds. [Rosenfeld, *Mathematics of Computation* (online 2026)](https://doi.org/10.1090/mcom/4243) · [Proof and route comparison](PROOF.md)

## Statements

```lean
theorem LonelyRunner.eight_real_speeds (s : Fin 8 → ℝ) (hs : Function.Injective s) (j : Fin 8) :
    ∃ t : ℝ, ∀ i : Fin 8, i ≠ j → 1 / 8 ≤ LonelyRunner.Gap (t * (s i - s j))

theorem LonelyRunner.eight_unconditional (v : Fin 7 → ℕ+) :
    ∃ t : ℝ, ∀ i, 1 / 8 ≤ LonelyRunner.Gap (t * ((v i : ℕ) : ℝ))

theorem LonelyRunner.eight_strict_gap_impossible {d : ℝ} (hd : 1 / 8 < d) :
    ¬ ∃ t : ℝ, ∀ i : Fin 7, d ≤ LonelyRunner.Gap (t * ((i.val + 1 : ℕ) : ℝ))

theorem LonelyRunnerConjecture.rosenfeld_eight_runners : LonelyRunnerConjecture.LRC 7
```

`Gap` is the norm on the unit additive circle. Its lower bound is equivalent to the same lower bound on the distance to every integer. The tuple theorem admits repeated positive integers, which simplifies composition. At the fixed threshold the two integer interfaces are equivalent. Take the distinct entries of a tuple, extend them to seven distinct positive speeds, and restrict the resulting witness to the original entries. Speeds 1 through 7 with observer 0 prove sharpness. [Real velocities](LonelyRunner/RealSpeeds.lean) · [Distance](LonelyRunner/Core.lean) · [Existence](Eight.lean) · [Sharpness](EightSpec.lean)

Prove2Me quantifies over a `Finset ℕ` of cardinality seven with positive elements. Its distance is the minimum of the fractional part and one minus the fractional part. The bridge enumerates the set by `Fin 7` and proves equality with `Gap`. The definition module and bridge were checked separately on Lean 4.36.0. The platform lists Lean 4.33.1 and Mathlib `0df444a`. Replay on that platform version remains untested. [Bridge](Prove2MeBridge.lean) · [Platform definitions](https://prove2.me/theorems/fc557e40-56fd-4a42-b939-6d6e7dc7181f) · [Platform target](https://prove2.me/theorems/199c7cee-b7b5-439c-b171-4855f5bdea5e)

## Verification

The v1.0.0 verification host had one AMD EPYC 7513 socket, 32 physical cores, 64 hardware threads, and 98,804,584 KiB of RAM. It ran Ubuntu 24.04.4 LTS, Linux 7.0.0-42-generic, and Lean 4.36.0 at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. GNU time reported the following measurements. Maximum RSS is the largest individual process value reported by GNU time. Concurrent replay requires additional memory.

| Operation | Wall time | User CPU (s) | System CPU (s) | Maximum RSS (KiB) | Exit |
|---|---:|---:|---:|---:|---:|
| Clean build of 728 source modules | 34:14.95 | 14,506.78 | 1,601.40 | 16,126,028 | 0 |
| Exact-name kernel replay of all 728 | 27:16.60 | 8,588.17 | 4,153.69 | 15,678,920 | 0 |
| Public module `Eight`, within that replay | 0:08.03 | 1.71 | 5.56 | 6,427,204 | 0 |
| Prove2Me definition module replay | 0:06.79 | 1.42 | 5.35 | 6,301,696 | 0 |
| `Prove2MeBridge` build | 0:02.95 | 1.89 | 1.08 | 6,913,420 | 0 |
| `Prove2MeBridge` exact-name replay | 0:06.85 | 1.44 | 5.39 | 6,436,780 | 0 |

The clean build peaked at **15.38 GiB**. Raising the gap to `1/7` and allowing zero speeds each caused the public theorem's build to exit **1**. Restoring the original source after each mutation gave build and exact-replay exits of **0**. [Per-module timings](release-assets/replay.tsv) · [Mutation receipts](evidence/independent-negative/) · [Bridge timings](evidence/bridge/metrics.tsv)

### Verification of the real-speed revision

The three entry targets rebuilt all 731 local modules from source with the pinned dependency cache. The CPU and memory figures below come from GNU time. Each fresh checker receives one exact module name. The measured run staggered three processes by 20 seconds on the 32-core host. The reproduction loop below runs them sequentially to reduce simultaneous memory use. [Environment and pinned revisions](evidence/v11/fresh/environment.tsv) · [Clean-build output](evidence/v11/fresh/build.log) · [Certificate mutations](AUDIT_V11.md)

| Operation | Wall time | User CPU (s) | System CPU (s) | Maximum RSS (KiB) | Exit |
|---|---:|---:|---:|---:|---:|
| Clean build of the three entry targets | 28:53.79 | 13,500.88 | 1,389.53 | 16,184,092 | 0 |
| Ordinary replay of `LonelyRunner.RealSpeeds` | 0:07.29 | 1.75 | 5.56 | 6,484,596 | 0 |
| Fresh replay of `Eight` | 2:10:56 | 7,720.83 | 134.00 | 16,728,600 | 0 |
| Fresh replay of `LonelyRunner.RealSpeeds` | 2:09:13 | 7,623.30 | 130.13 | 16,632,272 | 0 |
| Fresh replay of `Prove2MeBridge` | 2:12:26 | 7,797.03 | 148.72 | 16,727,364 | 0 |

All three stock empty-environment replays exited 0. Lake printed a manifest warning because the dependency declaration uses a commit hash and the lockfile records the release tag as its input revision. The checked-out Mathlib commit and all eight transitive dependency revisions matched the lockfile. [Fresh replay measurements and logs](evidence/v11/fresh/)

Lean rejected a missing residue-2 branch at `Cover37Cases.lean:22:101` and a one-bit change in a residue-zero mask at `Cover43Tables.lean:26:2`. Both damaged builds exited 1. Restoring the original source bytes gave exit 0 in each case. [Mutation receipts](evidence/v11/mutations/verdicts.tsv)

```text
'LonelyRunner.eight_real_speeds' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunner.eight_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'LonelyRunnerConjecture.rosenfeld_eight_runners' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproduce on Linux

Use a clean checkout of the revision under review, with elan, Python 3.11 or later and GNU time. Keep the dependency revisions in `lake-manifest.json`. The original 32-core run used 94 GiB of installed memory. Allow more than 16 GiB for the build and account for concurrently resident processes. The table above reports per-process peak RSS.

```sh
set -eu
python3 -B scripts/check_release.py
mkdir -p replay-local
export LEAN_NUM_THREADS=10
lake exe cache get
/usr/bin/time -v -o replay-local/build.time \
  lake build +Eight:olean +LonelyRunner.RealSpeeds:olean +Prove2MeBridge:olean \
  > replay-local/build.log 2>&1
ulimit -s 131072
for module in Eight LonelyRunner.RealSpeeds Prove2MeBridge; do
  /usr/bin/time -v -o "replay-local/$module.time" \
    lake env leanchecker --fresh --verbose "$module" > "replay-local/$module.log" 2>&1
done
```

For the original 728 exact-name replays, first build all frozen roots with `lake build`, then run `while read -r m; do lake env leanchecker --verbose "$m" || exit 1; done < exact-modules.txt`. Stock Lean 4.36.0 ordinarily checks the declarations of each named module against its imported environment. With `--fresh` it replays the entry's imported declarations as well, starting in an empty kernel environment. The frozen project roster, the two publication bridge modules, and the new real-speed module account for 731 local Lean sources. [Frozen sources](sources.sha256) · [Publication sources](publication-sources.sha256)

GitHub Actions runs the lightweight source, toolchain and checksum audit. The release assets include the 728-module replay table, a separate table of twenty prime-gate heads, and their SHA-256 checksums. Thirteen of those heads occur in the public theorem's dependency graph. Seven were verified separately. After downloading the three assets into one directory, run `sha256sum -c SHA256SUMS` there. [CI workflow](.github/workflows/audit.yml) · [Gate table](release-assets/twenty-heads.tsv)

## Attribution and licensing

External search programs and certificate generators are outside the trusted computing base for the theorem. They supply finite data. Lean checks the arithmetic and the proof that the branches cover every case. The formalization and its audit used multiple AI models. GPT-6.2 Astra coordinated proof integration and verification, GPT-6.2 Sol worked on certificate data, packaging and adversarial review, and DeepSeek V4.1 Flash 1017 worked on finite searches and certificate generation. Web Gemini in Neon Task mode reviewed the publication prose for this revision. The recorded acceptance evidence comes from Lean's kernel and stock `leanchecker`. The proof uses Mathlib and credited upstream formalizations for lower-dimensional results. The project provides component-specific licenses and upstream revision records. [Component notices](NOTICE) · [Upstream records](research07-upstream.tsv) · [Citation metadata](CITATION.cff)

The Zenodo archive for v1.0.0 has DOI [10.5281/zenodo.24621366](https://doi.org/10.5281/zenodo.24621366).

The Zenodo archive for v1.1.0 has DOI [10.5281/zenodo.24628242](https://doi.org/10.5281/zenodo.24628242). [GitHub Release v1.1.0](https://github.com/Hallllllll/lonely-runner-eight-lean4/releases/tag/v1.1.0)
