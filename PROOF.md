# Proof of the eight-runner case

`LonelyRunner.eight_unconditional` gives a real time at which the seven moving runners, with arbitrary positive integer speeds and repetitions allowed, are each at distance at least 1/8 from the stationary runner modulo one. `EightSpec.lean` relates this assertion to `Holds 7` and gives the sharpness obstruction at every strictly larger gap using speeds 1 through 7.

## Integer proof

1. `Eight.lean` applies the implication from `Holds 7` in `EightSpec.lean`. `SevenCompletion.lean` supplies that hypothesis using `prefix127_seven` in `ShortSeven127.lean`.
2. `EGMass.lean` takes a hypothetical failure and obtains a single primitive, injective, positive counterexample with two odd entries and an entry divisible by eight. For this same tuple, each original grid closure forces its prime to divide the product of the seven entries. The baseline argument also forces 840 to divide that product.
3. `SixExtraMass.lean` applies `GridDivisor.lean` to six auxiliary closures. The guards for 11 and 19 use grid parameters 44 and 38. The doubled grids are for 13, 23, 29 and 41. Their combined contribution is the divisor 11·13·19·23·29·41.
4. `EGMassSix.lean` combines the divisors by least common multiple. With the first 20 original primes, the exact inequality in `of_mass_with_shape` makes the resulting divisor incompatible with the product upper bound from `spread_product`. The same mass comparison falls short at the prefix ending at 113.
5. `ShortSeven127.lean` supplies the original closures. The early sources and `Campaign.P73.Seal` cover 31, 37, 43, 47, 53, 59, 61, 67, 71 and 73. The C1 modules cover 79, 83, 89, 97, 101, 103, 107, 109, 113 and 127. The route uses no gate at 17.

The finite grid proofs use checked lookup masks and branch coverage. C1 checks compressed pair and triple tables and combines individual root proofs. The auxiliary grids check their row facts and anchor branches. Measured tables supply data to the embedded certificates. Kernel replay checks the Lean declarations and their dependencies.

The standalone build also exposes the lower-dimensional entry points `BaseFour`, `BaseFive` and `SixBase`. See `sources.sha256` and `exact-modules.txt` for the exact project closure and `evidence/public` for the separately timed public contract and axiom checks.

## Comparison of proof routes

Write $S=\sum_{i=1}^7 v_i$ and $P=\prod_{i=1}^7 v_i$ for the sum and product of the speeds of a hypothetical primitive integer counterexample.

| Route | Bound | Role of finite computation |
|---|---|---|
| Rosenfeld, §4 (2025, published online 2026) | $P\le (28^6/7)^7$. The divisor 840 and all 27 primes in the paper’s prime set give a contradictory lower bound. | The 27 primes start at 31 and end at 163. |
| This formalization | Three points in one staircase cell give two differences and $S\le 2^{25}=33{,}554{,}432$. A pair of speeds with ratio greater than seven yields the weighted AM–GM bound $(16\cdot7^6)P\le (2^{25})^7$. | The first 20 primes of Rosenfeld's list end at 127. Six auxiliary grids force divisors 11, 13, 19, 23, 29 and 41. The least common multiple of 840 and all 26 primes exceeds the product bound. |
| Allikvere (2026), Remark 3.9 | For $k$ speeds the successive-minima comparison gives $S < (k+1)!k!/2^k$, hence $S<1{,}587{,}600$ at $k=7$, under the lower-dimensional hypotheses. | This separate estimate is a literature comparison. The Lean proof above uses the staircase estimate. |

The six auxiliary primes are disjoint from the 20 original primes. Truncating the original list at 113 leaves 19, and Lean checks that this shorter schedule with the same six extras falls below the mass threshold. This is a statement about the displayed inequality. [Rosenfeld, §4](https://arxiv.org/html/2509.14111) · [Allikvere, Remark 3.9](https://arxiv.org/html/2609.02604v2) · [Staircase bound](EGCutoff.lean) · [Product bound](EGSpread.lean) · [Mass comparison](EGMassSix.lean)

## From integer speeds to real velocities

Subtract the chosen runner's velocity and take the absolute values of the seven nonzero differences. The circle norm is even. The proof proceeds by induction over the number of relative speeds, using the integer theorem at each dimension. [Lean source](LonelyRunner/RealSpeeds.lean)

* **Common scale.** If the positive speeds share a real scale times an integer tuple, rescale an integer witnessing time. The closed inequality survives exactly.
* **Two opposite errors.** A rational-linear functional orders the speeds by the slopes $f(v_i)/v_i$. Equal slopes give the common-scale case. Otherwise choose adjacent distinct slopes. The slope of their sum lies strictly between them. Consequently every speed divided by that sum is irrational. Normalize the speeds by the sum, so the chosen pair adds to one.
* **Rounding with slack.** For $k+1$ normalized speeds $u_i$, simultaneous approximation gives nonzero errors $e_i=q u_i-z_i$ of magnitude less than $1/((k+1)(k+2))$. The chosen pair of errors adds to an integer of absolute value less than one, so the errors are opposite. Omit one of them and apply the preceding real-speed case at $1/(k+1)$. Rounding its witness to an integer costs at most $|e_i|/2$ at coordinate $i$. The margin $1/(k+1)-1/(k+2)$ exceeds that loss. Multiplication by the rounded integer preserves the modular identities, giving an actual witnessing time for the original speeds.

The result quantifies over every injective family of eight real velocities and every observer. The same time works for all seven other runners for that observer. Vico Bonfioli also supplies an earlier Lean formalization with an integer-speed entry. To the best of our knowledge as of November 28, 2026, that earlier entry covers positive integer speeds. Its name refers to the real witnessing time. [Bonfioli's pinned integer-speed entry](https://github.com/ElVec1o/lonely-runner-eight-and-nine-runners/blob/530e016509e14a39bf3e86dfb7121c8e9d30e321/lean/LRSpectrumFull/EightRunnersReal.lean)
