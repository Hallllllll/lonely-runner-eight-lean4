# Proof route through 127

`LonelyRunner.eight_unconditional` gives a real time at which the seven moving runners, with arbitrary positive integer speeds and repetitions allowed, are each at distance at least 1/8 from the stationary runner modulo one. `EightSpec.lean` relates this assertion to `Holds 7` and gives the sharpness obstruction at every strictly larger gap using speeds 1 through 7.

1. `Eight.lean` applies the implication from `Holds 7` in `EightSpec.lean`. `SevenCompletion.lean` supplies that hypothesis using `prefix127_seven` in `ShortSeven127.lean`.
2. `EGMass.lean` takes a hypothetical failure and obtains a single primitive, injective, positive counterexample with two odd entries and an entry divisible by eight. For this same tuple, each original grid closure forces its prime to divide the product of the seven entries. The baseline argument also forces 840 to divide that product.
3. `SixExtraMass.lean` applies `GridDivisor.lean` to six auxiliary closures. The guards for 11 and 19 use grid parameters 44 and 38. The doubled grids are for 13, 23, 29 and 41. Their combined contribution is the divisor 11·13·19·23·29·41.
4. `EGMassSix.lean` combines the divisors by least common multiple. With the first 20 original primes, the exact inequality in `of_mass_with_shape` makes the resulting divisor incompatible with the product upper bound from `spread_product`. The same mass comparison falls short at the prefix ending at 113.
5. `ShortSeven127.lean` supplies the original closures. The early sources and `Campaign.P73.Seal` cover 31, 37, 43, 47, 53, 59, 61, 67, 71 and 73. The C1 modules cover 79, 83, 89, 97, 101, 103, 107, 109, 113 and 127. The route uses no gate at 17.

The finite grid proofs use checked lookup masks and branch coverage. C1 checks compressed pair and triple tables and combines individual root proofs. The auxiliary grids check their row facts and anchor branches. Measured tables supply data to the embedded certificates. Kernel replay checks the Lean declarations and their dependencies.

The standalone build also exposes the lower-dimensional entry points `BaseFour`, `BaseFive` and `SixBase`. See `sources.sha256` and `exact-modules.txt` for the exact project closure and `evidence/public` for the separately timed public contract and axiom checks.
