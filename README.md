# Every Fibonacci Tail from `F_4` On Needs Exactly Five Colors

Unconditional pure-kernel Lean 4 (`v4.35.0`, targeted Mathlib imports) formalization
packaged for the Palomar Registry. It proves the exact chromatic numbers of the Fibonacci
tail integer distance graphs `G(ℤ, D_m)` (`D_m = {F_j : j ≥ m}` with `F_1 = F_2 = 1`) for
every `m ≥ 2`: `χ(G(ℤ, D_m)) = 5` for every `m ≥ 4`, and `χ(G(ℤ, D_2)) = χ(G(ℤ, D_3)) = 6`.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion destination:** https://mathdiscoveries.org/results/fibonacci-tail-distance-graphs
- **License:** Apache-2.0

## Main Results (`Challenge.lean`, 14 compared theorems)

Nine core results on the integers and finite intervals (`comparator-roles.json` role `core`):

- `FibonacciTailDistanceGraphs.not_four_colorable` (**C1**): for every `m ≥ 1` (in particular every `m ≥ 4`), `G(ℤ, D_m)` is not 4-colorable.
- `FibonacciTailDistanceGraphs.fiveColoring_isProper` (**C2**): for every `m ≥ 4`, the explicit `2 × 12` table coloring `n ↦ tableFive (n mod 2) (⌊6 n φ⌋ mod 12)` is a proper 5-coloring of `G(ℤ, D_m)`.
- `FibonacciTailDistanceGraphs.exact_five_colors_of_ge_four` (**C3**): for every `m ≥ 4`, `G(ℤ, D_m)` requires exactly 5 colors.
- `FibonacciTailDistanceGraphs.not_five_colorable_three` (**C4**): `G(ℤ, D_3)` (`D_3 = {2, 3, 5, 8, ...}`) is not 5-colorable (certified on `{0, ..., 36}` via a pure-kernel verified refutation tree, zero `native_decide`).
- `FibonacciTailDistanceGraphs.sixColoring_isProper` (**C5**): for every `m ≥ 2`, the explicit `2 × 6` table coloring `n ↦ tableSix (n mod 2) (⌊3 n φ⌋ mod 6)` is a proper 6-coloring of `G(ℤ, D_m)`.
- `FibonacciTailDistanceGraphs.exact_six_colors_two_and_three` (**C6**): both `G(ℤ, D_2)` and `G(ℤ, D_3)` require exactly 6 colors.

For m ≥ 4, put s = m + 1 if m ≡ 1 (mod 3), otherwise s = m, and T = 2 F_(s+3) − 1.

- `FibonacciTailDistanceGraphs.finite_four_colorable_iff` (**C7**) proves that a proper 4-coloring on the N vertices of [0,N) exists exactly when N < T.
- `FibonacciTailDistanceGraphs.not_four_colorable_at_threshold` (**C8**) proves that no proper 4-coloring exists on the T vertices of [0,T).
- `FibonacciTailDistanceGraphs.four_colorable_below_threshold` (**C9**) proves that a proper 4-coloring exists on the T − 1 vertices of [0,T − 1).

Five auxiliary results (`comparator-roles.json` role `aux`):

- `FibonacciTailDistanceGraphs.fib_mul_phi_eq` (**A1**): exact identity `F_j · φ = F_{j+1} - ψ^j` for all `j : ℕ`.
- `FibonacciTailDistanceGraphs.not_five_colorable_two_on_thirteen` (**A2**): `{0, ..., 12}` with `D_2` is not 5-colorable.
- `FibonacciTailDistanceGraphs.five_colorable_three_on_thirty_six` (**A3**): `{0, ..., 35}` with `D_3` admits a proper 5-coloring (proving sharpness of the 37-vertex interval threshold for `m = 3`).
- `FibonacciTailDistanceGraphs.not_five_colorable_three_on_thirty_seven` (**A4**) excludes five colors on the first 37 vertices for m = 3.
- `FibonacciTailDistanceGraphs.five_colorable_two_on_twelve` (**A5**) proves that a proper 5-coloring exists on the first 12 vertices for m = 2.

The statements compared for A3, A5 and C9 assert existence. Their proofs
construct colorings. In particular, the proof of A3 uses `witnessColoring36`.
The comparator checks the existence claim in each case without specifying
which witness the proof must use. C2 and C5 specify the actual table colorings.

## Definition Domain Conventions

- Fibonacci indexing uses Mathlib's `Nat.fib` (`F_0 = 0, F_1 = 1, F_2 = 1, F_3 = 2, F_4 = 3, F_5 = 5, ...`), matching `F_1 = F_2 = 1`, so `D_2 = {1, 2, 3, 5, ...}`, `D_3 = {2, 3, 5, 8, ...}`, and `D_4 = {3, 5, 8, 13, ...}`.
- Distance membership `InFibTail m |x - y|` operates over signed integers `x, y : ℤ`, avoiding any natural-number subtraction truncation; for `m ≥ 1`, every `F_j ≥ 1`, so adjacency is automatically irreflexive and symmetric.
- Modular residues `(n : ZMod 2)`, `(⌊6 n φ⌋ : ZMod 12)`, and `(⌊3 n φ⌋ : ZMod 6)` use exact integer-to-`ZMod` casts for all `n ∈ ℤ` (positive, zero, and negative), and `tableFive` / `tableSix` exhaustively cover `Fin 2 × Fin 12` and `Fin 2 × Fin 6` with zero default/fallback cases.

## Files

- `Challenge.lean`: tactic-free public definitions (10 definitions) and all 14 compared theorem stubs (`sorry` placeholders for Palomar Comparator).
- `Solution.lean`: re-exports `FibonacciTailDistanceGraphs` matching all 14 compared theorems in `comparator.json`.
- `FibonacciTailDistanceGraphs.lean`: root barrel re-exporting all proof modules.
- `FibonacciTailDistanceGraphs/Defs.lean`: the 10 public definitions.
- `FibonacciTailDistanceGraphs/LowerBoundFour.lean`: triangle-sharing 4-clique period forcing, Bézout period-2 collapse, and `not_four_colorable` (C1).
- `FibonacciTailDistanceGraphs/UpperBoundTables.lean`: `fib_mul_phi_eq` (A1), floor-shift quotient analysis, `fiveColoring_isProper` (C2), `exact_five_colors_of_ge_four` (C3), and `sixColoring_isProper` (C5).
- `FibonacciTailDistanceGraphs/FiniteRefutation.lean`: pure-kernel verified `Refute5` certificate checker and soundness theorem, 13-vertex `m = 2` refutation (A2), 37-vertex `m = 3` refutation (A4) and its consequence on the integers (C4), the existence of five-colorings on 36 vertices for `m = 3` (A3) and 12 vertices for `m = 2` (A5), and `exact_six_colors_two_and_three` (C6).
- `FibonacciTailDistanceGraphs/StepCycle.lean` treats coprime steps around a cycle, used on both sides of the threshold (C8, C9).
- `FibonacciTailDistanceGraphs/Obstruction.lean` rules out four colors at the endpoint using the punctured cycle (C8).
- `FibonacciTailDistanceGraphs/ColumnGeometry.lean` locates the exceptional columns and the two intervening runs (C9).
- `FibonacciTailDistanceGraphs/ColumnColoring.lean` assigns colors and checks the allowed differences (C9).
- `FibonacciTailDistanceGraphs/TailArithmetic.lean` connects the cycle and column arguments to all the required Fibonacci distances (C8, C9).
- `FibonacciTailDistanceGraphs/FiniteThreshold.lean` proves C8 and C9 on finite intervals and uses restriction to obtain the criterion for every size (C7).
- `FibonacciTailDistanceGraphs/Verify.lean`: kernel `#print axioms` harness over 43 explicitly listed public declarations (all 14 compared theorems plus 29 supporting declarations; `Sanity.lean` is built separately).
- `FibonacciTailDistanceGraphs/Sanity.lean`: 32 theorems covering 20 definition tests for the 10 public definitions, 7 hypothesis witnesses for the 7 conditional compared theorems and 5 finite endpoint checks.
- `FibonacciTailDistanceGraphs/BARRIERS.md`: records zero outside-Lean barriers (14 of 14 compared statements proved in Lean 4).

## Build and Check

```bash
lake exe cache get
lake build
lake env lean FibonacciTailDistanceGraphs/Verify.lean
lake build FibonacciTailDistanceGraphs.Sanity
```

`lake build` compiles the default Lake targets (`FibonacciTailDistanceGraphs`, `Challenge`, and `Solution`). `Verify.lean` checks kernel axioms across 43 listed library declarations (including all 14 compared theorems), confirming only Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` outside `Challenge.lean` and zero `native_decide`. Independent `Challenge`/`Solution` equivalence checking runs via Palomar Comparator after submission.

The clique maximum and the two subsequential limits are proved only in the companion text.

## Reproducing the finite checks

The released library includes `FibonacciTailDistanceGraphs/axioms.out` with
43 queries for 42 theorems and lemmas plus the definition `witnessColoring36`.

The SAT replay cited in `FibonacciTailDistanceGraphs/fidelity.json` tests both endpoints for each of
`m = 4, …, 9` and the five-color endpoints for `m = 2, 3`. These finite tests
are separate from the Lean proof for arbitrary sizes. Each vertex must
receive at least one color, and adjacent vertices cannot share any color.
Choosing one of the available colors at each vertex therefore suffices.
Permuting the colors lets us fix the color of vertex zero. In the `sat(N, k, ds, tag)`
function below, the list comprehension `cls = [[v(i, c) for c in range(k)] for i in range(N)]`
emits the at-least-one-color clause `[v(i, 0), ..., v(i, k - 1)]` for every vertex `i`
before the edge-exclusion loops append `[-v(i, c), -v(i + d, c)]` and the symmetry-breaking
unit clause `[v(0, 0)]`.

<details>
<summary>Encoding and solver log for all 16 cases</summary>

Save the entire Python code block below as `replay` (no extension) in an
empty directory. With Kissat on the path, run `python3 replay` there.
It writes a DIMACS file per case. Compare the SHA-256 digests with
[`sat-replay.json`](FibonacciTailDistanceGraphs/sat-replay.json).
A replay with Kissat 4.0.4 reproduced the original 16 files byte for byte
and matched every verdict. Elapsed times in the original log vary by machine.

Script SHA-256 `4420d589b3efc035d6c5d238fb8313aaea603564b138a84ccc0794996ea0d626`

```python
import subprocess, sys, os, time

HERE = os.path.dirname(os.path.abspath(__file__))


def fib(n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, a + b
    return a


def D(m, N):
    return sorted({fib(j) for j in range(m, 60) if 0 < fib(j) < N})


def sat(N, k, ds, tag):
    v = lambda i, c: i * k + c + 1
    cls = [[v(i, c) for c in range(k)] for i in range(N)]
    for d in ds:
        for i in range(N - d):
            for c in range(k):
                cls.append([-v(i, c), -v(i + d, c)])
    cls.append([v(0, 0)])  # colour symmetry: vertex 0 gets colour 0
    path = os.path.join(HERE, tag + '.cnf')
    with open(path, 'w') as f:
        f.write('p cnf %d %d\n' % (N * k, len(cls)))
        for c in cls:
            f.write(' '.join(map(str, c)) + ' 0\n')
    r = subprocess.run(['kissat', '-q', path], capture_output=True, text=True,
                       timeout=250)
    return {10: 'SAT', 20: 'UNSAT'}.get(r.returncode, 'rc%d' % r.returncode)


cases = [(2, 12, 5), (2, 13, 5), (3, 36, 5), (3, 37, 5)]
for m in [4, 5, 6, 7, 8, 9]:
    s = m + 1 if m % 3 == 1 else m
    T = 2 * fib(s + 3) - 1
    cases += [(m, T - 1, 4), (m, T, 4)]
for m, N, k in cases:
    t = time.time()
    out = sat(N, k, D(m, N + 1), 'm%d_N%d_k%d' % (m, N, k))
    print('m=%d N=%d k=%d -> %s (%.1fs)' % (m, N, k, out, time.time() - t),
          flush=True)
```

Original log SHA-256 `b1130b5430b67e6bdf00116a647450b7d08c3ed668df5cc6aa45294cc161078e`

```text
m=2 N=12 k=5 -> SAT (0.3s)
m=2 N=13 k=5 -> UNSAT (0.2s)
m=3 N=36 k=5 -> SAT (0.6s)
m=3 N=37 k=5 -> UNSAT (13.3s)
m=4 N=40 k=4 -> SAT (1.0s)
m=4 N=41 k=4 -> UNSAT (0.2s)
m=5 N=40 k=4 -> SAT (0.0s)
m=5 N=41 k=4 -> UNSAT (0.1s)
m=6 N=66 k=4 -> SAT (0.1s)
m=6 N=67 k=4 -> UNSAT (0.5s)
m=7 N=176 k=4 -> SAT (0.3s)
m=7 N=177 k=4 -> UNSAT (0.2s)
m=8 N=176 k=4 -> SAT (3.9s)
m=8 N=177 k=4 -> UNSAT (2.1s)
m=9 N=286 k=4 -> SAT (0.4s)
m=9 N=287 k=4 -> UNSAT (2.1s)
```

</details>

## Prior Work

- J. Barajas and O. Serra, [Distance graphs with maximum chromatic number](https://doi.org/10.46298/dmtcs.3391) (2005). The classification in the abstract gives the integer lower bound using four consecutive Fibonacci distances starting at an even term. The sharp interval criterion and colorings use separate arguments.
- A. Kemnitz and M. Marangio, [Chromatic numbers of integer distance graphs](https://doi.org/10.1016/S0012-365X(00)00243-0) (2001). Abstract read. For the parity result we rely on its attribution in Barajas and Serra.

- H. Ardal, D. S. Gunderson, V. Jungić, B. M. Landman, and K. Williamson, [Ramsey results involving the Fibonacci numbers](https://www.fq.math.ca/Papers1/46_47-1/landman11-08.pdf), *Fibonacci Quart.* 46/47 (2008/09), no. 1, 10–17 (Theorem 4.4 gives a 6-coloring of the positive integers avoiding Fibonacci differences `D_2`, proving `doa(F) ≤ 5`).
- W. J. Wesley, [The Fibonacci numbers are not 3-accessible](https://arxiv.org/abs/2609.33744), arXiv:2609.33744 (2026) — quotes Ardal et al. (2008/09) and studies 3-accessibility of `F`.
- O. Quester, [On some properties of accessible sets](https://arxiv.org/abs/2405.05356), arXiv:2405.05356 (2024) — relates degree of accessibility and chromatic number of integer distance graphs (`2 ≤ doa(F) ≤ 5`).
- S. Farhangi and J. Grytczuk, [Distance graphs and arithmetic progressions](https://doi.org/10.5281/zenodo.10687810), *Integers* 21A (2021), A11 — notes a 6-coloring of the Fibonacci distance graph avoiding arbitrarily long monochromatic forward paths.
- Y. Peres and W. Schlag, [Two Erdős problems on lacunary sequences: chromatic number and Diophantine approximation](https://arxiv.org/abs/0706.0223), *Bull. Lond. Math. Soc.* 42 (2010), 295–300 (arXiv:0706.0223) — finiteness bounds for lacunary integer distance graphs.
- G. G. Chappell, [Coloring distance graphs on the integers](https://arxiv.org/abs/math/9805084), arXiv:math/9805084 (1998) — proper 4-colorings for infinite divisibility-chain distance sets.
- J. Cervantes and M. Krebs, [A generalization of Zhu's theorem on six-valent integer distance graphs](https://arxiv.org/abs/2303.06276), arXiv:2303.06276 (2023) — surveys Zhu's classification of 3-element integer distance sets.
- N. Singh, [Proof of the finiteness of the chromatic number of two-dimensional lacunary distance graphs](https://arxiv.org/abs/2606.22539), arXiv:2606.22539 (2026) — finiteness of chromatic number for two-dimensional lacunary distance graphs.
- J. Davidson, [Coloring monomial Cayley graphs: the one-parameter case](https://arxiv.org/abs/2610.09474), arXiv:2610.09474 (2026) — Cayley graphs with unit-modulus steps in the plane (relative context, not integer Fibonacci graphs).
- A. Srivastava, [Fractional chromatic numbers and chromatic numbers for the Fibonacci distance graphs](https://doi.org/10.1080/00150517.2025.2503249), *Fibonacci Quart.* 63(2) (2025), 456–468. We read the published abstract only. It treats ordinary and fractional coloring for Fibonacci distances. Its overlap with the integer tail classification (including m = 3 and m ≥ 4) and the sharp finite intervals is unknown. We make no priority claim.
- A. Srivastava, [Motzkin's maximal density problem with Fibonacci numbers](https://doi.org/10.1080/00150517.2026.2662363), *Fibonacci Quart.* (2026) (Crossref metadata and OpenAlex `W7168254794` abstract read; paywalled full article not read — reports irrationality of Motzkin's maximal density `μ(D_2)`, which together with `μ(D_2) ≤ 1/5` and Ardal et al. implies `χ(G(ℤ, D_2)) = 6`, without transferring to `D_3` or `m ≥ 4`).

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
