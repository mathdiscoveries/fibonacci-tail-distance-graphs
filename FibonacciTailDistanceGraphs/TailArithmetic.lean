module

public import FibonacciTailDistanceGraphs.Obstruction
public import FibonacciTailDistanceGraphs.ColumnColoring
public import Mathlib.Data.Nat.Fib.Basic

@[expose] public section

namespace FibonacciTailDistanceGraphs.Threshold

open Nat (fib)

lemma fib_parity (n : ℕ) : fib n % 2 = if n % 3 = 0 then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n+3 =>
      have prev := ih n (by omega)
      have h2 : fib (n+2) = fib n + fib (n+1) := Nat.fib_add_two
      have h3 : fib (n+3) = fib (n+1) + fib (n+2) := Nat.fib_add_two
      split_ifs at prev ⊢ <;> omega

variable {m s b c : ℕ}

lemma parameters (hm : 4 ≤ m) (hs : s = if m % 3 = 1 then m+1 else m)
    (eb : b = fib (s+1)) (ec : c = fib (s+2)) :
    m ≤ s ∧ 5 ≤ b ∧ b+4 ≤ c ∧ c+3 ≤ 2*b ∧ b.Coprime c ∧ c % 2 = 1 ∧
    (b % 2 ≠ 0 → s = m) := by
  have h5 : 5 ≤ s := by split at hs <;> omega
  have f5 := Nat.fib_mono h5
  have f4 := Nat.fib_mono (show 4 ≤ s-1 by omega)
  rw [show fib 5 = 5 by decide] at f5
  rw [show fib 4 = 3 by decide] at f4
  have rec1 : fib (s-1+2) = fib (s-1) + fib (s-1+1) := Nat.fib_add_two
  rw [show s-1+2 = s+1 by omega, show s-1+1 = s by omega] at rec1
  have rec2 : fib (s+2) = fib s + fib (s+1) := Nat.fib_add_two
  have cp : b.Coprime c := by
    rw [eb, ec]
    exact Nat.fib_coprime_fib_succ (s+1)
  have bp := fib_parity (s+1)
  have cp' := fib_parity (s+2)
  refine ⟨by split at hs <;> omega, by omega, by omega, by omega, cp, ?_, ?_⟩
  · split at hs <;> split at cp' <;> omega
  · split at hs <;> split at bp <;> omega

/-- Translate the five required distances to Fibonacci indices. -/
lemma required (hms : m ≤ s) (eb : b = fib (s+1)) (ec : c = fib (s+2))
    {x y : ℕ} (e : y+b = x+c ∨ y = x+b ∨ y = x+c ∨ y = x+b+c ∨ y = x+b+2*c) :
    ∃ j, m ≤ j ∧ y = x + fib j := by
  have h2 : fib (s+2) = fib s + fib (s+1) := Nat.fib_add_two
  have h3 : fib (s+3) = fib (s+1) + fib (s+2) := Nat.fib_add_two
  have h4 : fib (s+4) = fib (s+2) + fib (s+3) := Nat.fib_add_two
  rcases e with e | e | e | e | e
  · exact ⟨s, hms, by omega⟩
  · exact ⟨s+1, by omega, by omega⟩
  · exact ⟨s+2, by omega, by omega⟩
  · exact ⟨s+3, by omega, by omega⟩
  · exact ⟨s+4, by omega, by omega⟩

/-- The first disjunct is the original distance F_m when the tail was
shifted. The next index s+5 already exceeds the interval. -/
lemma classify (hs : s = if m % 3 = 1 then m+1 else m)
    (eb : b = fib (s+1)) (ec : c = fib (s+2))
    {x y j : ℕ} (hy : y < 2*(b+c)-2) (hj : m ≤ j) (e : y = x + fib j) :
    (s ≠ m ∧ y+c = x+2*b) ∨ y+b = x+c ∨ y = x+b ∨ y = x+c ∨
      y = x+b+c ∨ y = x+b+2*c := by
  have h2 : fib (s+2) = fib s + fib (s+1) := Nat.fib_add_two
  have h3 : fib (s+3) = fib (s+1) + fib (s+2) := Nat.fib_add_two
  have h4 : fib (s+4) = fib (s+2) + fib (s+3) := Nat.fib_add_two
  have h5 : fib (s+5) = fib (s+3) + fib (s+4) := Nat.fib_add_two
  have bound : j < s+5 := by
    by_contra! bad
    have := Nat.fib_mono bad
    omega
  by_cases shift : j < s
  · have he : s = m+1 ∧ j = m := by split at hs <;> omega
    have h1 : fib (m+2) = fib m + fib (m+1) := Nat.fib_add_two
    have E : fib (s+1) = fib j + fib s := by rw [he.1, he.2]; exact h1
    left
    omega
  right
  rcases (show j = s ∨ j = s+1 ∨ j = s+2 ∨ j = s+3 ∨ j = s+4 by omega)
    with rfl | rfl | rfl | rfl | rfl <;> omega

theorem impossible (hm : 4 ≤ m) (hs : s = if m % 3 = 1 then m+1 else m)
    (C : ℕ → Fin 4)
    (proper : ∀ x y j, x < 2*fib (s+3)-1 → y < 2*fib (s+3)-1 →
      m ≤ j → y = x + fib j → C x ≠ C y) : False := by
  obtain ⟨hms, hb, ha, _, co, odd, _⟩ := parameters hm hs rfl rfl
  have h3 : fib (s+3) = fib (s+1) + fib (s+2) := Nat.fib_add_two
  rw [h3] at proper
  apply obstruction _ _ (by omega) (by omega) co odd C
  intro x y hx hy e
  obtain ⟨j, hj, ej⟩ := required hms rfl rfl e
  exact proper x y j hx hy hj ej

theorem construct (hm : 4 ≤ m) (hs : s = if m % 3 = 1 then m+1 else m) :
    ∃ C : ℕ → Fin 4, ∀ x y j, x < 2*fib (s+3)-2 → y < 2*fib (s+3)-2 →
      m ≤ j → y = x + fib j → C x ≠ C y := by
  let b := fib (s+1)
  let c := fib (s+2)
  have eb : b = fib (s+1) := rfl
  have ec : c = fib (s+2) := rfl
  obtain ⟨_, hb, ha, hg, co, odd, noShift⟩ := parameters hm hs eb ec
  have h3 : fib (s+3) = b+c := Nat.fib_add_two
  rw [h3]
  by_cases even : b % 2 = 0
  · obtain ⟨C, ok⟩ := even_construction b (b+c) even (by omega)
      (Nat.coprime_self_add_right.mpr co)
    refine ⟨C, ?_⟩
    intro x y j hx hy hj e
    apply ok x y hx hy
    have := classify hs eb ec hy hj e
    omega
  · obtain ⟨C, ok⟩ := column_construction b c hb ha hg co odd
    refine ⟨C, ?_⟩
    intro x y j hx hy hj e
    apply ok x y hx hy
    have := classify hs eb ec hy hj e
    have eq := noShift even
    unfold Across
    omega

end FibonacciTailDistanceGraphs.Threshold
