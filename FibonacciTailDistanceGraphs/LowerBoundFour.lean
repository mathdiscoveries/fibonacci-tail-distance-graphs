module

public import FibonacciTailDistanceGraphs.Defs
import Mathlib.Tactic.Linarith

@[expose] public section

namespace FibonacciTailDistanceGraphs

/-!
# Lower Bound `χ(G(ℤ, D_m)) ≥ 5` for Every `m ≥ 1`

Two 4-cliques `A_n = {n, n + F_{m+1}, n + F_{m+2}, n + F_{m+3}}` and
`B_n = {n, n + F_{m+2}, n + F_{m+3}, n + F_{m+4}}` share a triangle, forcing any proper
4-coloring to have period `F_{m+4} - F_{m+1} = 2 F_{m+2}`. Applying the same argument to
`D_{m+1} ⊆ D_m` gives period `2 F_{m+3}`, and Bézout for consecutive Fibonacci numbers
forces period `2`, contradicting the existence of an even Fibonacci distance `F_{3m} ∈ D_m`.
-/

private lemma fib_add_two_int (k : ℕ) :
    (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
  exact_mod_cast Nat.fib_add_two

private lemma fin4_eq_of_ne_three {a b c d e : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c)
    (hea : e ≠ a) (heb : e ≠ b) (hec : e ≠ c) : d = e := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have hd := d.isLt; have he := e.isLt
  have h1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
  have h2 : a.val ≠ c.val := fun h => hac (Fin.ext h)
  have h3 : b.val ≠ c.val := fun h => hbc (Fin.ext h)
  have h4 : d.val ≠ a.val := fun h => hda (Fin.ext h)
  have h5 : d.val ≠ b.val := fun h => hdb (Fin.ext h)
  have h6 : d.val ≠ c.val := fun h => hdc (Fin.ext h)
  have h7 : e.val ≠ a.val := fun h => hea (Fin.ext h)
  have h8 : e.val ≠ b.val := fun h => heb (Fin.ext h)
  have h9 : e.val ≠ c.val := fun h => hec (Fin.ext h)
  exact Fin.ext (by omega)

private lemma inFibTail_abs_sub {m j : ℕ} {x y : ℤ}
    (hm : m ≤ j) (h : y - x = (Nat.fib j : ℤ)) :
    InFibTail m |x - y| := by
  refine ⟨j, hm, ?_⟩
  have hnonneg : (0 : ℤ) ≤ (Nat.fib j : ℤ) := Int.natCast_nonneg _
  rw [abs_sub_comm, h, abs_of_nonneg hnonneg]

theorem four_coloring_period_two_fib (m : ℕ) (c : ℤ → Fin 4)
    (hm : 1 ≤ m) (hc : IsProperFibTailColoring m 4 c) (n : ℤ) :
    c (n + 2 * (Nat.fib (m + 2) : ℤ)) = c n := by
  have _ := hm
  let z : ℤ := n - (Nat.fib (m + 1) : ℤ)
  let x0 : ℤ := z
  let x1 : ℤ := z + (Nat.fib (m + 1) : ℤ)
  let x2 : ℤ := z + (Nat.fib (m + 2) : ℤ)
  let x3 : ℤ := z + (Nat.fib (m + 3) : ℤ)
  let x4 : ℤ := z + (Nat.fib (m + 4) : ℤ)
  have hf2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := fib_add_two_int m
  have hf3 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := fib_add_two_int (m + 1)
  have hf4 : (Nat.fib (m + 4) : ℤ) = (Nat.fib (m + 2) : ℤ) + (Nat.fib (m + 3) : ℤ) := fib_add_two_int (m + 2)
  have h02 : c x0 ≠ c x2 := hc x0 x2 (inFibTail_abs_sub (j := m + 2) (by omega) (by dsimp [x0, x2]; omega))
  have h03 : c x0 ≠ c x3 := hc x0 x3 (inFibTail_abs_sub (j := m + 3) (by omega) (by dsimp [x0, x3]; omega))
  have h23 : c x2 ≠ c x3 := hc x2 x3 (inFibTail_abs_sub (j := m + 1) (by omega) (by dsimp [x2, x3]; omega))
  have h10 : c x1 ≠ c x0 := (hc x0 x1 (inFibTail_abs_sub (j := m + 1) (by omega) (by dsimp [x0, x1]; omega))).symm
  have h12 : c x1 ≠ c x2 := hc x1 x2 (inFibTail_abs_sub (j := m) (by omega) (by dsimp [x1, x2]; omega))
  have h13 : c x1 ≠ c x3 := hc x1 x3 (inFibTail_abs_sub (j := m + 2) (by omega) (by dsimp [x1, x3]; omega))
  have h40 : c x4 ≠ c x0 := (hc x0 x4 (inFibTail_abs_sub (j := m + 4) (by omega) (by dsimp [x0, x4]; omega))).symm
  have h42 : c x4 ≠ c x2 := (hc x2 x4 (inFibTail_abs_sub (j := m + 3) (by omega) (by dsimp [x2, x4]; omega))).symm
  have h43 : c x4 ≠ c x3 := (hc x3 x4 (inFibTail_abs_sub (j := m + 2) (by omega) (by dsimp [x3, x4]; omega))).symm
  have heq : c x4 = c x1 :=
    fin4_eq_of_ne_three h02 h03 h23 h40 h42 h43 h10 h12 h13
  have hx1 : x1 = n := by dsimp [x1, z]; omega
  have hx4 : x4 = n + 2 * (Nat.fib (m + 2) : ℤ) := by dsimp [x4, z]; omega
  rw [hx4, hx1] at heq
  exact heq

private def HasPeriod {α : Type*} (c : ℤ → α) (p : ℤ) : Prop :=
  ∀ n : ℤ, c (n + p) = c n

private lemma hasPeriod_neg {α : Type*} {c : ℤ → α} {p : ℤ} (hp : HasPeriod c p) :
    HasPeriod c (-p) := by
  intro n
  have := hp (n - p)
  have h1 : n - p + p = n := by omega
  rw [h1] at this
  have h2 : n + -p = n - p := by omega
  rw [h2, this]

private lemma hasPeriod_add {α : Type*} {c : ℤ → α} {p q : ℤ}
    (hp : HasPeriod c p) (hq : HasPeriod c q) : HasPeriod c (p + q) := by
  intro n
  have h : n + (p + q) = (n + p) + q := by omega
  rw [h, hq (n + p), hp n]

private lemma hasPeriod_mul {α : Type*} {c : ℤ → α} {p : ℤ}
    (hp : HasPeriod c p) (k : ℤ) : HasPeriod c (k * p) := by
  induction k using Int.induction_on with
  | zero =>
    intro n; simp
  | succ i ih =>
    have h : ((i : ℤ) + 1) * p = (i : ℤ) * p + p := by ring_nf
    rw [h]
    exact hasPeriod_add ih hp
  | pred i ih =>
    have h : (-(i : ℤ) - 1) * p = -(i : ℤ) * p + (-p) := by ring_nf
    rw [h]
    exact hasPeriod_add ih (hasPeriod_neg hp)

private lemma fib_bezout (k : ℕ) :
    ∃ u v : ℤ, u * (Nat.fib k : ℤ) + v * (Nat.fib (k + 1) : ℤ) = 1 := by
  induction k with
  | zero =>
    exact ⟨0, 1, by simp⟩
  | succ k ih =>
    rcases ih with ⟨u, v, huv⟩
    refine ⟨v - u, u, ?_⟩
    have hf : (Nat.fib (k + 2) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) :=
      fib_add_two_int k
    change (v - u) * (Nat.fib (k + 1) : ℤ) + u * (Nat.fib (k + 2) : ℤ) = 1
    rw [hf]
    linarith

private lemma fib_three_mul_even (k : ℕ) : ∃ t : ℕ, Nat.fib (3 * k) = 2 * t := by
  induction k with
  | zero =>
    exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨Nat.fib (3 * k + 1) + t, ?_⟩
    have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
    rw [h1]
    have h2 : Nat.fib (3 * k + 3) = Nat.fib (3 * k + 1) + Nat.fib (3 * k + 2) := Nat.fib_add_two
    have h3 : Nat.fib (3 * k + 2) = Nat.fib (3 * k) + Nat.fib (3 * k + 1) := Nat.fib_add_two
    omega

theorem not_four_colorable (m : ℕ) (hm : 1 ≤ m) :
    ¬ FibTailColorable m 4 := by
  rintro ⟨c, hc⟩
  have hc_succ : IsProperFibTailColoring (m + 1) 4 c := by
    intro x y ⟨j, hj, hjd⟩
    exact hc x y ⟨j, by omega, hjd⟩
  have hp1 : HasPeriod c (2 * (Nat.fib (m + 2) : ℤ)) :=
    four_coloring_period_two_fib m c hm hc
  have hp2 : HasPeriod c (2 * (Nat.fib (m + 3) : ℤ)) :=
    four_coloring_period_two_fib (m + 1) c (by omega) hc_succ
  rcases fib_bezout (m + 2) with ⟨u, v, huv⟩
  have h2 : HasPeriod c 2 := by
    have hsum : u * (2 * (Nat.fib (m + 2) : ℤ)) + v * (2 * (Nat.fib (m + 3) : ℤ)) = 2 := by
      linarith
    rw [← hsum]
    exact hasPeriod_add (hasPeriod_mul hp1 u) (hasPeriod_mul hp2 v)
  rcases fib_three_mul_even m with ⟨t, ht⟩
  have hpt : HasPeriod c (Nat.fib (3 * m) : ℤ) := by
    have hcast : (Nat.fib (3 * m) : ℤ) = (t : ℤ) * 2 := by omega
    rw [hcast]
    exact hasPeriod_mul h2 t
  have hsame : c (Nat.fib (3 * m) : ℤ) = c 0 := by
    simpa using hpt 0
  have hdiff : c 0 ≠ c (Nat.fib (3 * m) : ℤ) := by
    refine hc 0 (Nat.fib (3 * m) : ℤ) ?_
    exact inFibTail_abs_sub (j := 3 * m) (by omega) (by omega)
  exact hdiff hsame.symm

end FibonacciTailDistanceGraphs
