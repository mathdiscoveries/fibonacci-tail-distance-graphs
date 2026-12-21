module

public import FibonacciTailDistanceGraphs.ColumnGeometry

@[expose] public section

namespace FibonacciTailDistanceGraphs.Threshold

/-- On 0 < i < k fix the first bit to i mod 2. On k < i < c fix
the second bit instead. The free bit alternates vertically. Its starting
value at either end of a run is chosen for the adjacent special column.

At 0 the three levels read (0,0), (0,1), (1,1). At k they read
(1-p,p), (p,p), (p,1-p) for p = k mod 2. -/
def paint (c k i h : ℕ) : Fin 4 :=
  if i = 0 then bits (h / 2) ((h+1) / 2)
  else if i = k then bits (k + (h+1) / 2 + 1) (k + h / 2)
  else if i < k then bits i (h + if i = 1 then 0 else k+1)
  else bits (h + if i+1 = c then 1 else k+1) i

variable {c k i j u v : ℕ}

lemma paint_vertical : paint c k i u ≠ paint c k i (u+1) := by
  intro e
  unfold paint at e
  split_ifs at e <;> have := bits_eq e <;> omega

/-- Except at the four joins, the alternating fixed bit suffices.
At a join, only level 2 of the outgoing special column or level 0
of the incoming one needs the free bit on its neighbor. -/
lemma paint_across (lo : 2 < k) (hi : k+2 < c) (odd : c % 2 = 1)
    (bi : i < c) (bj : j < c) (next : i+1 = j ∨ i+1 = j+c)
    (src : i = 0 ∨ i = k → u ≤ 2 ∧ (u = 2 → v = 2))
    (dst : j = 0 ∨ j = k → v ≤ 2 ∧ (v = 0 → u = 0)) :
    paint c k i u ≠ paint c k j v := by
  intro e
  by_cases i0 : i = 0
  · have := src (.inl i0)
    have j1 : j = 1 := by omega
    simp only [paint, i0, j1, ite_true, show 1 ≠ 0 by decide, show 1 ≠ k by omega,
      ite_false, show 1 < k by omega] at e
    have := bits_eq e
    omega
  by_cases j0 : j = 0
  · have := dst (.inl j0)
    have last : i+1 = c := by omega
    simp only [paint, i0, j0, show i ≠ k by omega, show ¬i < k by omega,
      last, ite_false, ite_true] at e
    have := bits_eq e
    omega
  have adv : i+1 = j := by omega
  by_cases ik : i = k
  · have := src (.inr ik)
    simp only [paint, j0, ik, show k ≠ 0 by omega, show j ≠ k by omega,
      show ¬j < k by omega, show j+1 ≠ c by omega, ite_true, ite_false] at e
    have := bits_eq e
    omega
  by_cases jk : j = k
  · have := dst (.inr jk)
    simp only [paint, i0, ik, jk, show k ≠ 0 by omega, show i < k by omega,
      show i ≠ 1 by omega, ite_true, ite_false] at e
    have := bits_eq e
    omega
  by_cases il : i < k
  · simp only [paint, i0, j0, ik, jk, il, show j < k by omega, ite_true, ite_false] at e
    have := bits_eq e
    omega
  · simp only [paint, i0, j0, ik, jk, il, show ¬j < k by omega, ite_false] at e
    have := bits_eq e
    omega

/-- Construction with two exceptional columns, valid for every vertical
edge and every signed displacement in Across. -/
theorem column_construction (b c : ℕ) (hb : 5 ≤ b) (ha : b+4 ≤ c)
    (hg : c+3 ≤ 2*b) (co : b.Coprime c) (odd : c % 2 = 1) :
    ∃ C : ℕ → Fin 4, ∀ x y, x < 2*(b+c)-2 → y < 2*(b+c)-2 →
      (y = x+c ∨ Across b c x y ∨ Across b c y x) → C x ≠ C y := by
  obtain ⟨k, I, lo, hi, bd, vert, step, exc⟩ := column_order hb ha hg co
  let C := fun x => paint c k (I x) (level c x)
  have across : ∀ x y, x < 2*(b+c)-2 → y < 2*(b+c)-2 → Across b c x y → C x ≠ C y := by
    intro x y hx hy h
    have ends := end_levels hb ha hg hx hy h
    exact paint_across lo hi odd (bd x) (bd y) (step x y h.residue)
      (fun he => ends.1 (exc x he)) (fun he => ends.2 (exc y he))
  refine ⟨C, ?_⟩
  intro x y hx hy e
  rcases e with rfl | e | e
  · unfold C
    rw [vert, level_step (by omega : x+c < 4*c)]
    apply paint_vertical
  · exact across x y hx hy e
  · exact (across y x hy hx e).symm

end FibonacciTailDistanceGraphs.Threshold
