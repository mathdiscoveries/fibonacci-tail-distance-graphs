module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace FibonacciTailDistanceGraphs

/-!
# Fibonacci Tail Distance Graphs: Exact Chromatic Numbers

Let `F_j = Nat.fib j` (so `F_1 = F_2 = 1`, `F_3 = 2`, `F_4 = 3`, `F_5 = 5`, ...), and
let `D_m = {F_j : j ≥ m}` be the `m`-th Fibonacci tail distance set.
The integer distance graph `G(ℤ, D_m)` has vertex set `ℤ` and edges `{x, y}` whenever
`|x - y| ∈ D_m`.

This file states the exact chromatic numbers of `G(ℤ, D_m)` for all `m ≥ 2`:
- `χ(G(ℤ, D_m)) = 5` for every `m ≥ 4`, realized by an explicit `2 × 12` table in
  parity and `⌊6 n φ⌋ mod 12`;
- `χ(G(ℤ, D_2)) = χ(G(ℤ, D_3)) = 6`, with upper bound realized by an explicit `2 × 6`
  table in parity and `⌊3 n φ⌋ mod 6`, and sharp finite lower bounds on `{0, ..., 12}`
  (`m = 2`) and `{0, ..., 36}` (`m = 3`, while `{0, ..., 35}` is 5-colorable).
-/

/-- Membership of an integer distance `d` in the `m`-th Fibonacci tail `D_m = {F_j : j ≥ m}`
    with `F_1 = F_2 = 1` (`Nat.fib`). -/
def InFibTail (m : ℕ) (d : ℤ) : Prop :=
  ∃ j : ℕ, m ≤ j ∧ (Nat.fib j : ℤ) = d

/-- A coloring `c : ℤ → Fin k` is proper for the integer distance graph `G(ℤ, D_m)` if
    every pair of integers whose distance lies in `D_m` receives distinct colors. -/
def IsProperFibTailColoring (m k : ℕ) (c : ℤ → Fin k) : Prop :=
  ∀ x y : ℤ, InFibTail m |x - y| → c x ≠ c y

/-- Existence of a proper `k`-coloring of `G(ℤ, D_m)`. -/
def FibTailColorable (m k : ℕ) : Prop :=
  ∃ c : ℤ → Fin k, IsProperFibTailColoring m k c

/-- A coloring `c : Fin N → Fin k` is proper on the induced interval `{0, ..., N - 1}`
    of `G(ℤ, D_m)`. -/
def IsProperFiniteColoring (m k N : ℕ) (c : Fin N → Fin k) : Prop :=
  ∀ u v : Fin N, InFibTail m |(u : ℤ) - (v : ℤ)| → c u ≠ c v

/-- The golden ratio `φ = (1 + √5) / 2`. -/
noncomputable def phi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- The golden conjugate `ψ = (1 - √5) / 2`. -/
noncomputable def psi : ℝ :=
  (1 - Real.sqrt 5) / 2

/-- Explicit `2 × 12` table for the 5-coloring of `G(ℤ, D_m)` (`m ≥ 4`), indexed by
    parity (`ZMod 2`) and `⌊6 n φ⌋ mod 12` (`ZMod 12`). -/
def tableFive : ZMod 2 → ZMod 12 → Fin 5
  | ⟨0, _⟩, ⟨0, _⟩ => 4
  | ⟨0, _⟩, ⟨1, _⟩ => 4
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨0, _⟩, ⟨3, _⟩ => 4
  | ⟨0, _⟩, ⟨4, _⟩ => 4
  | ⟨0, _⟩, ⟨5, _⟩ => 3
  | ⟨0, _⟩, ⟨6, _⟩ => 3
  | ⟨0, _⟩, ⟨7, _⟩ => 3
  | ⟨0, _⟩, ⟨8, _⟩ => 3
  | ⟨0, _⟩, ⟨9, _⟩ => 3
  | ⟨0, _⟩, ⟨10, _⟩ => 2
  | ⟨0, _⟩, ⟨11, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨3, _⟩ => 0
  | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨5, _⟩ => 0
  | ⟨1, _⟩, ⟨6, _⟩ => 0
  | ⟨1, _⟩, ⟨7, _⟩ => 0
  | ⟨1, _⟩, ⟨8, _⟩ => 1
  | ⟨1, _⟩, ⟨9, _⟩ => 1
  | ⟨1, _⟩, ⟨10, _⟩ => 1
  | ⟨1, _⟩, ⟨11, _⟩ => 1

/-- Explicit 5-coloring `n ↦ tableFive (n mod 2) (⌊6 n φ⌋ mod 12)`. -/
noncomputable def fiveColoring (n : ℤ) : Fin 5 :=
  tableFive (n : ZMod 2) (Int.floor (6 * (n : ℝ) * phi) : ZMod 12)

/-- Explicit `2 × 6` table for the 6-coloring of `G(ℤ, D_m)` (`m ≥ 2`), indexed by
    parity (`ZMod 2`) and `⌊3 n φ⌋ mod 6` (`ZMod 6`). -/
def tableSix : ZMod 2 → ZMod 6 → Fin 6
  | ⟨0, _⟩, ⟨0, _⟩ => 5
  | ⟨0, _⟩, ⟨1, _⟩ => 5
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨0, _⟩, ⟨3, _⟩ => 4
  | ⟨0, _⟩, ⟨4, _⟩ => 3
  | ⟨0, _⟩, ⟨5, _⟩ => 3
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨4, _⟩ => 0
  | ⟨1, _⟩, ⟨5, _⟩ => 0

/-- Explicit 6-coloring `n ↦ tableSix (n mod 2) (⌊3 n φ⌋ mod 6)`. -/
noncomputable def sixColoring (n : ℤ) : Fin 6 :=
  tableSix (n : ZMod 2) (Int.floor (3 * (n : ℝ) * phi) : ZMod 6)

/-! ## Compared Theorems (14 statements, 9 core and 5 auxiliary) -/

/-- Core (C1): for every `m ≥ 1` (in particular every `m ≥ 4`), `G(ℤ, D_m)` is not
    4-colorable. -/
theorem not_four_colorable (m : ℕ) (hm : 1 ≤ m) :
    ¬ FibTailColorable m 4 := by
  sorry

/-- Auxiliary (A1): exact Binet-type shift identity `F_j · φ = F_{j+1} - ψ^j` for all `j : ℕ`. -/
theorem fib_mul_phi_eq (j : ℕ) :
    (Nat.fib j : ℝ) * phi = (Nat.fib (j + 1) : ℝ) - psi ^ j := by
  sorry

/-- Core (C2): for every `m ≥ 4`, the explicit `2 × 12` table coloring `fiveColoring`
    is a proper 5-coloring of `G(ℤ, D_m)`. -/
theorem fiveColoring_isProper (m : ℕ) (hm : 4 ≤ m) :
    IsProperFibTailColoring m 5 fiveColoring := by
  sorry

/-- Core (C3): for every `m ≥ 4`, `G(ℤ, D_m)` requires exactly 5 colors. -/
theorem exact_five_colors_of_ge_four (m : ℕ) (hm : 4 ≤ m) :
    FibTailColorable m 5 ∧ ¬ FibTailColorable m 4 := by
  sorry

/-- Auxiliary (A2, finite obstruction for m = 2): the 13-vertex induced subgraph `{0, ..., 12}` of
    `G(ℤ, D_2)` is not 5-colorable. -/
theorem not_five_colorable_two_on_thirteen :
    ¬ ∃ c : Fin 13 → Fin 5, IsProperFiniteColoring 2 5 13 c := by
  sorry

/-- Auxiliary (A3, sharpness for m = 3): the 36-vertex induced subgraph `{0, ..., 35}` of
    `G(ℤ, D_3)` is 5-colorable (showing the 37-vertex lower bound is sharp). -/
theorem five_colorable_three_on_thirty_six :
    ∃ c : Fin 36 → Fin 5, IsProperFiniteColoring 3 5 36 c := by
  sorry

/-- Core (C4): `G(ℤ, D_3)` (with `D_3 = {2, 3, 5, 8, ...}`) is not 5-colorable. -/
theorem not_five_colorable_three :
    ¬ FibTailColorable 3 5 := by
  sorry

/-- Core (C5): for every `m ≥ 2`, the explicit `2 × 6` table coloring `sixColoring`
    is a proper 6-coloring of `G(ℤ, D_m)`. -/
theorem sixColoring_isProper (m : ℕ) (hm : 2 ≤ m) :
    IsProperFibTailColoring m 6 sixColoring := by
  sorry

/-- Core (C6): both `G(ℤ, D_2)` and `G(ℤ, D_3)` require exactly 6 colors. -/
theorem exact_six_colors_two_and_three :
    (FibTailColorable 2 6 ∧ ¬ FibTailColorable 2 5) ∧
    (FibTailColorable 3 6 ∧ ¬ FibTailColorable 3 5) := by
  sorry

/-! ## Exact four-color threshold on finite intervals -/

/-- C8. No four-coloring exists on T = 2 F_(s+3) − 1 vertices. -/
theorem not_four_colorable_at_threshold (m : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    ¬ ∃ C : Fin (2 * Nat.fib (s + 3) - 1) → Fin 4,
      IsProperFiniteColoring m 4 (2 * Nat.fib (s + 3) - 1) C := by
  sorry

/-- C9. One fewer vertex admits a four-coloring, including all original tail distances. -/
theorem four_colorable_below_threshold (m : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    ∃ C : Fin (2 * Nat.fib (s + 3) - 2) → Fin 4,
      IsProperFiniteColoring m 4 (2 * Nat.fib (s + 3) - 2) C := by
  sorry

/-- C7. Exact criterion for an interval of any size, including zero. -/
theorem finite_four_colorable_iff (m N : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    (∃ C : Fin N → Fin 4, IsProperFiniteColoring m 4 N C) ↔
      N < 2 * Nat.fib (s + 3) - 1 := by
  sorry

/- A4. For m = 3 the first 37 vertices forbid five colors. -/
theorem not_five_colorable_three_on_thirty_seven :
    ¬ ∃ c : Fin 37 → Fin 5, IsProperFiniteColoring 3 5 37 c := by
  sorry

/- A5. For m = 2 five colors suffice on the first 12 vertices. -/
theorem five_colorable_two_on_twelve :
    ∃ c : Fin 12 → Fin 5, IsProperFiniteColoring 2 5 12 c := by
  sorry

end FibonacciTailDistanceGraphs
