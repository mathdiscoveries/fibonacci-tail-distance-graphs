module

public import FibonacciTailDistanceGraphs.Defs
public import FibonacciTailDistanceGraphs.TailArithmetic

@[expose] public section

namespace FibonacciTailDistanceGraphs

/-- Restrict by the canonical inclusion of the shorter initial interval. -/
lemma restrict_four_coloring {m N M : ℕ} (le : M ≤ N)
    (h : ∃ C : Fin N → Fin 4, IsProperFiniteColoring m 4 N C) :
    ∃ C : Fin M → Fin 4, IsProperFiniteColoring m 4 M C := by
  obtain ⟨C, proper⟩ := h
  exact ⟨fun x => C (Fin.castLE le x),
    fun u v e => proper (Fin.castLE le u) (Fin.castLE le v) e⟩

/-- At the first failing size there is no proper four-coloring. -/
theorem not_four_colorable_at_threshold (m : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    ¬ ∃ C : Fin (2 * Nat.fib (s + 3) - 1) → Fin 4,
      IsProperFiniteColoring m 4 (2 * Nat.fib (s + 3) - 1) C := by
  intro s
  rintro ⟨C, proper⟩
  let N := 2 * Nat.fib (s+3) - 1
  let f := fun x : ℕ => if h : x < N then C ⟨x, h⟩ else 0
  apply Threshold.impossible hm (s := s) rfl f
  intro x y j hx hy hj he
  unfold f
  rw [dite_eq_left hx, dite_eq_left hy]
  apply proper
  refine ⟨j, hj, ?_⟩
  change (Nat.fib j : ℤ) = |(x : ℤ) - (y : ℤ)|
  rw [abs_sub_comm, abs_of_nonneg (by omega : 0 ≤ (y : ℤ) - x)]
  omega

/-- One fewer vertex admits a four-coloring, including all original tail distances. -/
theorem four_colorable_below_threshold (m : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    ∃ C : Fin (2 * Nat.fib (s + 3) - 2) → Fin 4,
      IsProperFiniteColoring m 4 (2 * Nat.fib (s + 3) - 2) C := by
  intro s
  obtain ⟨C, proper⟩ := Threshold.construct hm (s := s) rfl
  refine ⟨fun u => C u.val, ?_⟩
  intro u v
  rintro ⟨j, hj, he⟩
  rcases le_total u.val v.val with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by omega : 0 ≤ (v.val : ℤ) - u.val)] at he
    exact proper _ _ j u.isLt v.isLt hj (by omega)
  · rw [abs_of_nonneg (by omega : 0 ≤ (u.val : ℤ) - v.val)] at he
    exact (proper _ _ j v.isLt u.isLt hj (by omega)).symm

/-- Exact criterion for an interval of any size, including zero. -/
theorem finite_four_colorable_iff (m N : ℕ) (hm : 4 ≤ m) :
    let s := if m % 3 = 1 then m + 1 else m
    (∃ C : Fin N → Fin 4, IsProperFiniteColoring m 4 N C) ↔
      N < 2 * Nat.fib (s + 3) - 1 := by
  intro s
  constructor
  · intro h
    by_contra! bad
    exact not_four_colorable_at_threshold m hm (restrict_four_coloring bad h)
  · intro h
    have le : N ≤ 2 * Nat.fib (s+3) - 2 := by omega
    exact restrict_four_coloring le (four_colorable_below_threshold m hm)

end FibonacciTailDistanceGraphs
