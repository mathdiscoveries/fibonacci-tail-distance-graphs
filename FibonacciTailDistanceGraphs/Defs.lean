module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.ZMod.Defs

@[expose] public section

namespace FibonacciTailDistanceGraphs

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

end FibonacciTailDistanceGraphs
