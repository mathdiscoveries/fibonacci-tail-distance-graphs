# `FibonacciTailDistanceGraphs`: Library Notes

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization of the
exact chromatic numbers of the Fibonacci tail distance graphs `G(ℤ, D_m)` (`D_m = {F_j : j ≥ m}`,
`F_1 = F_2 = 1`) for all `m ≥ 2`.

## Proof Architecture

1. **`Defs.lean`**: Defines `InFibTail`, `IsProperFibTailColoring`, `FibTailColorable`,
   `IsProperFiniteColoring`, `phi`, `psi`, `tableFive`, `fiveColoring`, `tableSix`, and `sixColoring`.
2. **`LowerBoundFour.lean`**: Proves `four_coloring_period_two_fib` (two 4-cliques sharing a
   triangle force period `2 F_{m+2}`) and `not_four_colorable` (Bézout for consecutive Fibonacci
   numbers forces period `2`, contradicting the even distance `F_{3m} ∈ D_m`).
3. **`UpperBoundTables.lean`**: Proves `fib_mul_phi_eq` (`F_j · φ = F_{j+1} - ψ^j`), bounds
   `6 |ψ|^j < 1` (`j ≥ 4`) and `3 |ψ|^j < 1` (`j ≥ 3`), derives the period-6 quotient shifts, and
   proves `fiveColoring_isProper`, `exact_five_colors_of_ge_four`, and `sixColoring_isProper`.
4. **`FiniteRefutation.lean`**: Defines a minimal 2-constructor refutation tree `Refute5 N`, proves
   `checkRoot_sound` by pure structural induction (zero `native_decide`), certifies non-5-colorability
   on `{0, ..., 12}` (`D_2`) and `{0, ..., 36}` (`D_3`), exhibits `witnessColoring36` for sharpness
   on `{0, ..., 35}`, supplies a five-coloring of `{0, ..., 11}` for `D_2`, and concludes `exact_six_colors_two_and_three`.
5. **`Sanity.lean` and `Verify.lean`**: `Sanity.lean` has 32 theorems covering
   20 definition tests, 7 witnesses for the 7 conditional compared theorems and
   5 finite endpoint checks. `Verify.lean` queries axioms for 43 declarations.
6. **FiniteThreshold.lean** combines the obstruction in Obstruction.lean and the two cases of the construction, then restricts by the order embedding of initial intervals. StepCycle.lean treats punctured cycles. ColumnGeometry.lean and ColumnColoring.lean use explicit colors for the exceptional columns and their two intervening runs. TailArithmetic.lean connects these arguments to the Fibonacci distances.

## Trust Boundary

All 14 compared theorems (9 core + 5 auxiliary) are proved unconditionally in pure-kernel Lean 4
with zero `sorry` outside `Challenge.lean`, zero `native_decide`, zero external hypotheses, and
Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

The clique maximum and the two subsequential limits are proved only in the companion text.

The statement review in `fidelity.json` is a historical record. Its note
“axioms.out is not in this folder” refers to the review packet. The released
library includes `FibonacciTailDistanceGraphs/axioms.out` with 43 queries
for 42 theorems and lemmas plus the definition `witnessColoring36`.
See the [encoding and SAT log](../README.md#reproducing-the-finite-checks) for the endpoint replay.
