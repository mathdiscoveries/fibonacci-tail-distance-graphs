module

public import FibonacciTailDistanceGraphs.StepCycle

@[expose] public section

namespace FibonacciTailDistanceGraphs.Threshold

/-- A step cycle of odd length with residue zero removed has endpoints
b and n-b. They cannot both be marked if marks alternate. -/
lemma path_ends {b n : ℕ} (hb : 0 < b) (hn : b < n)
    (co : b.Coprime n) (odd : n % 2 = 1) (Q : ℕ → Prop)
    (flip : ∀ x y, 0 < x → x < n → 0 < y → y < n →
      (x + b = y ∨ x + b = y + n) → (Q x ↔ ¬Q y))
    (first : Q b) (last : Q (n-b)) : False := by
  have walk : ∀ i : ℕ, 0 < i → i < n → ∀ y, 0 < y → y < n →
      b * i ≡ y [MOD n] → (Q y ↔ i % 2 = 1) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro _ hi y ly uy ey
      by_cases z : i = 0
      · subst i
        rw [Nat.zero_add, Nat.mul_one] at ey
        rw [← ey.eq_of_lt_of_lt hn uy]
        exact iff_of_true first rfl
      let x := b*i % n
      have ux : x < n := Nat.mod_lt _ (by omega)
      have ex : b*i ≡ x [MOD n] := (Nat.mod_modEq _ _).symm
      have lx : 0 < x := by
        by_contra! h
        have eq : b*i ≡ b*0 [MOD n] := by
          rw [Nat.mul_zero, ← show x = 0 by omega]
          exact ex
        have := (eq.cancel_left_of_coprime co.symm).eq_of_lt_of_lt
          (by omega) (by omega)
        omega
      rw [Nat.mul_succ] at ey
      have step := short_step ux hn uy ((ex.symm.add_right b).trans ey)
      have alt := flip x y lx ux ly uy step
      have old := ih (by omega) (by omega) x lx ux ex
      rw [← not_iff_not, ← alt, old]
      omega
  have endStep : b * (n-1) ≡ n-b [MOD n] := by
    apply Nat.ModEq.add_right_cancel' b
    rw [← Nat.mul_succ, show (n-1).succ = n by omega, Nat.sub_add_cancel hn.le]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left n b)).trans
      Nat.modulus_modEq_zero.symm
  have := (walk (n-1) (by omega) (by omega) (n-b) (by omega) (by omega) endStep).mp last
  omega

/-- In a rectangle with all six inequalities, a specified color occurs
on exactly one of the two opposite edges. -/
lemma flip_mark : ∀ a b c d z : Fin 4, a ≠ b → a ≠ c → a ≠ d →
    b ≠ c → b ≠ d → c ≠ d →
    ((a = z ∨ b = z) ↔ ¬(c = z ∨ d = z)) := by
  decide

/-- The path is indexed by shifted starts x+1 of c-edges. Its two end
edges start at b-1 and b+c-1, sharing the vertex whose color we mark. -/
theorem obstruction (b c : ℕ) (hb : 2 ≤ b) (hc : b < c)
    (co : b.Coprime c) (odd : c % 2 = 1) (C : ℕ → Fin 4)
    (edges : ∀ x y, x < 2*(b+c)-1 → y < 2*(b+c)-1 →
      (y+b = x+c ∨ y = x+b ∨ y = x+c ∨ y = x+b+c ∨ y = x+b+2*c) →
      C x ≠ C y) : False := by
  let Q := fun t : ℕ => C (t-1) = C (b+c-1) ∨ C (t-1+c) = C (b+c-1)
  have rect : ∀ x y, 0 < x → x < 2*b+c → 0 < y → y < 2*b+c →
      (x+b = y ∨ x+b+c = y) → (Q x ↔ ¬Q y) := by
    intro x y lx ux ly uy step
    unfold Q
    apply flip_mark
    · apply edges <;> omega
    · apply edges <;> omega
    · apply edges <;> omega
    · rcases step with h | h
      · exact (edges _ _ (by omega) (by omega) (by omega)).symm
      · apply edges <;> omega
    · apply edges <;> omega
    · apply edges <;> omega
  refine path_ends (b := b) (n := 2*b+c) (by omega) (by omega)
    ((Nat.coprime_mul_right_add_right b c 2).mpr co) (by omega) Q ?_ ?_ ?_
  · intro x y lx ux ly uy step
    rcases step with h | h
    · exact rect x y lx ux ly uy (.inl h)
    · have alt := rect y x ly uy lx ux (.inr (by omega))
      exact ⟨fun hx hy => alt.mp hy hx, fun hy => Classical.byContradiction fun hx => hy (alt.mpr hx)⟩
  · right
    rw [show b-1+c = b+c-1 by omega]
  · left
    rw [show 2*b+c-b-1 = b+c-1 by omega]

end FibonacciTailDistanceGraphs.Threshold
