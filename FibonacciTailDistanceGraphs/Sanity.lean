module

public import FibonacciTailDistanceGraphs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FibonacciTailDistanceGraphs.Sanity

/-!
# Definition Tests and Hypothesis-Satisfiability Witnesses (`FibonacciTailDistanceGraphs`)

- Part 1: 20 affirmative and negative tests covering all 10 public definitions in `Challenge.lean`.
- Part 2: witnesses for all seven conditional theorems.
- Part 3: finite endpoint checks in all three residue classes and at size zero.
-/

/-! ## Part 1: Affirmative and Negative Tests for All 10 Public Definitions -/

theorem inFibTail_pos : InFibTail 4 3 :=
  ⟨4, le_rfl, by decide⟩

theorem inFibTail_neg : ¬ InFibTail 4 2 := by
  rintro ⟨j, hj4, hjd⟩
  have hge : 3 ≤ Nat.fib j := by
    have h4 : Nat.fib 4 = 3 := by decide
    have hmono := Nat.fib_mono hj4
    omega
  omega

theorem isProperFibTailColoring_pos : IsProperFibTailColoring 4 5 fiveColoring :=
  fiveColoring_isProper 4 le_rfl

theorem isProperFibTailColoring_neg : ¬ IsProperFibTailColoring 4 5 (fun _ => (0 : Fin 5)) := by
  intro h
  have h3 : InFibTail 4 |(0 : ℤ) - 3| := ⟨4, le_rfl, by decide⟩
  exact h 0 3 h3 rfl

theorem fibTailColorable_pos : FibTailColorable 4 5 :=
  ⟨fiveColoring, fiveColoring_isProper 4 le_rfl⟩

theorem fibTailColorable_neg : ¬ FibTailColorable 4 4 :=
  not_four_colorable 4 (by omega)

theorem isProperFiniteColoring_pos : IsProperFiniteColoring 3 5 36 witnessColoring36 :=
  witnessColoring36_isProper

theorem isProperFiniteColoring_neg :
    ¬ IsProperFiniteColoring 3 5 36 (fun _ => (0 : Fin 5)) := by
  intro h
  have h2 : InFibTail 3 |((0 : Fin 36) : ℤ) - ((2 : Fin 36) : ℤ)| :=
    ⟨3, le_rfl, by decide⟩
  exact h 0 2 h2 rfl

theorem phi_pos : (1 : ℝ) < phi := by
  unfold phi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

theorem phi_neg : phi ≠ 2 := by
  unfold phi
  intro h
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem psi_pos : psi < (0 : ℝ) := by
  unfold psi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  nlinarith

theorem psi_neg : psi ≠ 0 := by
  unfold psi
  intro h
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

theorem tableFive_pos : tableFive 0 0 = 4 := by
  decide

theorem tableFive_neg : tableFive 0 0 ≠ 0 := by
  decide

theorem fiveColoring_pos : fiveColoring 0 = 4 := by
  simp [fiveColoring, tableFive]

theorem fiveColoring_neg : fiveColoring 0 ≠ 0 := by
  simp [fiveColoring, tableFive]

theorem tableSix_pos : tableSix 0 0 = 5 := by
  decide

theorem tableSix_neg : tableSix 1 0 ≠ 5 := by
  decide

theorem sixColoring_pos : sixColoring 0 = 5 := by
  simp [sixColoring, tableSix]

theorem sixColoring_neg : sixColoring 0 ≠ 0 := by
  simp [sixColoring, tableSix]

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All 7 Conditional Compared Theorems -/

theorem nonvac_not_four_colorable :
    ∃ (m : ℕ) (_ : 1 ≤ m), True :=
  ⟨4, by omega, trivial⟩

theorem nonvac_fiveColoring_isProper :
    ∃ (m : ℕ) (_ : 4 ≤ m) (x : ℤ) (y : ℤ) (_ : InFibTail m |x - y|), True :=
  ⟨4, le_rfl, 0, 3, ⟨4, le_rfl, by decide⟩, trivial⟩

theorem nonvac_exact_five_colors_of_ge_four :
    ∃ (m : ℕ) (_ : 4 ≤ m), True :=
  ⟨4, le_rfl, trivial⟩

theorem nonvac_sixColoring_isProper :
    ∃ (m : ℕ) (_ : 2 ≤ m) (x : ℤ) (y : ℤ) (_ : InFibTail m |x - y|), True :=
  ⟨2, le_rfl, 0, 1, ⟨2, le_rfl, by decide⟩, trivial⟩

theorem nonvac_not_four_colorable_at_threshold :
    ∃ (m : ℕ) (_ : 4 ≤ m), True :=
  ⟨4, le_rfl, trivial⟩

theorem nonvac_four_colorable_below_threshold :
    ∃ (m : ℕ) (_ : 4 ≤ m), True :=
  ⟨6, by decide, trivial⟩

theorem nonvac_finite_four_colorable_iff :
    ∃ (m N : ℕ) (_ : 4 ≤ m), True :=
  ⟨5, 40, by decide, trivial⟩

/-! ## Part 3: Finite threshold examples -/

theorem shifted_distance : InFibTail 4 3 ∧ ¬InFibTail 5 3 := by
  refine ⟨inFibTail_pos, ?_⟩
  rintro ⟨j, hj, h⟩
  have bound := Nat.fib_mono hj
  rw [show Nat.fib 5 = 5 by decide] at bound
  omega

theorem endpoints_4 :
    (∃ C : Fin 40 → Fin 4, IsProperFiniteColoring 4 4 40 C) ∧
    ¬ (∃ C : Fin 41 → Fin 4, IsProperFiniteColoring 4 4 41 C) :=
  ⟨four_colorable_below_threshold 4 (by decide),
    not_four_colorable_at_threshold 4 (by decide)⟩

theorem endpoints_5 :
    (∃ C : Fin 40 → Fin 4, IsProperFiniteColoring 5 4 40 C) ∧
    ¬ (∃ C : Fin 41 → Fin 4, IsProperFiniteColoring 5 4 41 C) :=
  ⟨four_colorable_below_threshold 5 (by decide),
    not_four_colorable_at_threshold 5 (by decide)⟩

theorem endpoints_6 :
    (∃ C : Fin 66 → Fin 4, IsProperFiniteColoring 6 4 66 C) ∧
    ¬ (∃ C : Fin 67 → Fin 4, IsProperFiniteColoring 6 4 67 C) :=
  ⟨four_colorable_below_threshold 6 (by decide),
    not_four_colorable_at_threshold 6 (by decide)⟩

theorem empty_interval :
    ∃ C : Fin 0 → Fin 4, IsProperFiniteColoring 6 4 0 C :=
  (finite_four_colorable_iff 6 0 (by decide)).mpr (by decide)

end FibonacciTailDistanceGraphs.Sanity
