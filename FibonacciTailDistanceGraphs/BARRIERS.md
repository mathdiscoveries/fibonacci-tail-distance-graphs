# Outside-Lean Barriers (`FibonacciTailDistanceGraphs`)

**Outside-Lean barriers: 0** (14 of 14 compared statements proved in Lean 4).

All 14 tracked claims (9 core chromatic-number theorems C1–C9 and 5 auxiliary shift/witness/sharpness
theorems A1–A5) are formalized unconditionally in pure-kernel Lean 4 (`v4.35.0` + targeted Mathlib
imports) with zero external hypotheses, zero `sorry` outside `Challenge.lean` Comparator stubs,
zero `native_decide`, and Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
In particular, both the 13-vertex `m = 2` and 37-vertex `m = 3` non-5-colorability lower bounds are
certified directly in the Lean 4 kernel via the verified `Refute5` proof-tree checker.

## Primary Antecedents and Literature Scope (Not Lean Hypotheses)

The Lean proofs use no literature result as a hypothesis. The clique maximum and the two subsequential limits are proved only in the companion text.

- J. Barajas and O. Serra, [Distance graphs with maximum chromatic number](https://doi.org/10.46298/dmtcs.3391) (2005). The classification in the abstract gives the integer lower bound using four consecutive Fibonacci distances starting at an even term. The sharp interval criterion and colorings use separate arguments.
- A. Kemnitz and M. Marangio, [Chromatic numbers of integer distance graphs](https://doi.org/10.1016/S0012-365X(00)00243-0) (2001). Abstract read. For the parity result we rely on its attribution in Barajas and Serra.
- **H. Ardal, D. S. Gunderson, V. Jungić, B. M. Landman, and K. Williamson**, *Ramsey results
  involving the Fibonacci numbers*, *Fibonacci Quart.* 46/47 (2008/09), no. 1, 10–17 (Theorem 4.4,
  full text read via `fq.math.ca`): supplies the prior 6-coloring upper bound for the full Fibonacci
  set `D_2` on the positive integers (which extends to all of `ℤ` by translation of finite intervals
  and compactness). Our package proves an independent closed-form `2 × 6` quotient table coloring
  (`sixColoring_isProper`) directly on `ℤ` and establishes the matching lower bound `χ ≥ 6` for
  `m = 2, 3` alongside the exact `χ = 5` classification for all `m ≥ 4`.
- **W. J. Wesley**, *The Fibonacci numbers are not 3-accessible*, arXiv:2609.33744 (2026):
  Lemma 2 (with `a = 0, b = 1`) states the exact shift identity `F_j · φ = F_{j+1} - ψ^j`
  (formalized here as `fib_mul_phi_eq`), and Lemma 3 uses a floor modulo a finite modulus together
  with periodic Fibonacci residues and a small conjugate error to restrict shifts (for avoiding long
  monochromatic paths in accessibility, whereas our `fiveColoring` and `sixColoring` forbid every
  single monochromatic edge via explicit `2 × 12` and `2 × 6` parity-quotient tables).
- **A. Srivastava (2026)**, *Motzkin's maximal density problem with Fibonacci numbers*, *Fibonacci Quart.* (2026), `doi:10.1080/00150517.2026.2662363` (Crossref metadata and OpenAlex `W7168254794` indexed abstract read; paywalled full article not inspected): reports that Motzkin's maximal density `μ(D_2)` of the full Fibonacci set `D_2` is irrational. Because consecutive gaps in any `D_2`-independent set are at least 4, never 5, and never two consecutive 4s (since `8 ∈ D_2`), successive gap pairs sum to at least 10, giving `μ(D_2) ≤ 1/5`; irrationality forces `μ(D_2) < 1/5`, ruling out a 5-coloring of `G(ℤ^+, D_2)` and, with Ardal et al. (2008/09) and compactness, implying `χ(G(ℤ, D_2)) = 6`. This gap argument relies on distance `1 ∈ D_2` and does not transfer to `D_3`, the 13- or 37-vertex finite thresholds, or `m ≥ 4`.
- **Access caveat (A. Srivastava, 2025):** A. Srivastava, *Fractional chromatic numbers and chromatic
  numbers for the Fibonacci distance graphs*, *Fibonacci Quart.* 63(2) (2025), 456–468
  (`doi:10.1080/00150517.2025.2503249`). We read the published abstract only. It treats ordinary and fractional coloring for Fibonacci distances. Its overlap with the integer tail classification (including m = 3 and m ≥ 4) and the sharp finite intervals is unknown. We make no priority claim.
