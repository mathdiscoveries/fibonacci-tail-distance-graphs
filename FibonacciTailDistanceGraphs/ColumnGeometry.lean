module

public import FibonacciTailDistanceGraphs.StepCycle

@[expose] public section

namespace FibonacciTailDistanceGraphs.Threshold

variable {b c k x y : ℕ}

/-- The two exceptional residues differ by 1. Neither one nor two steps
of size b in either direction can bridge that gap. -/
lemma separation (hb : 5 ≤ b) (ha : b+4 ≤ c) (hg : c+3 ≤ 2*b)
    (hk : k < c) (ek : b*k ≡ 1 [MOD c]) : 2 < k ∧ k+2 < c := by
  have h : 0 < k := coord_pos (by omega) (by omega) ek
  have lo : 2 < k := by
    by_contra! bad
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [Nat.mul_one] at ek
      have := ek.eq_of_lt_of_lt (by omega) (by omega)
      omega
    · rw [Nat.mul_two] at ek
      have := short_step (by omega) (by omega) (by omega) ek
      omega
  refine ⟨lo, ?_⟩
  by_contra! bad
  have zero : b*c ≡ 0 [MOD c] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left c b)
  rcases (show c = k+1 ∨ c = k+2 by omega) with h1 | h2
  · have e : 1+b ≡ 0 [MOD c] := by
      apply (ek.symm.add_right b).trans
      rwa [← Nat.mul_succ, show k.succ = c from h1.symm]
    have := e.eq_of_lt_of_lt (by omega) (by omega)
    omega
  · have e : 1+b+b ≡ 0 [MOD c] := by
      apply ((ek.symm.add_right b).add_right b).trans
      rwa [← Nat.mul_succ, ← Nat.mul_succ, show k.succ.succ = c from h2.symm]
    have := short_step (by omega) (by omega) (by omega) e
    omega

/-- Index columns from the residue b-2, using b as the step.
Index k corresponds to the residue b-1. -/
lemma column_order (hb : 5 ≤ b) (ha : b+4 ≤ c) (hg : c+3 ≤ 2*b)
    (co : b.Coprime c) :
    ∃ (k : ℕ) (I : ℕ → ℕ), 2 < k ∧ k+2 < c ∧ (∀ x, I x < c) ∧
      (∀ x, I (x+c) = I x) ∧
      (∀ x y, x+b ≡ y [MOD c] → I x + 1 = I y ∨ I x + 1 = I y + c) ∧
      (∀ x, I x = 0 ∨ I x = k → x ≡ b-2 [MOD c] ∨ x ≡ b-1 [MOD c]) := by
  obtain ⟨J, spec⟩ := coordinates co (by omega)
  let o := c+2-b
  let I := fun x => J (x+o)
  have idx : ∀ x, b * I x ≡ x+o [MOD c] := fun x => (spec _).2
  have bd : ∀ x, I x < c := fun x => (spec _).1
  have sep := separation hb ha hg (spec 1).1 (spec 1).2
  refine ⟨J 1, I, sep.1, sep.2, bd, ?_, ?_, ?_⟩
  · intro x
    apply Nat.ModEq.eq_of_lt_of_lt _ (bd _) (bd _)
    apply Nat.ModEq.cancel_left_of_coprime co.symm
    apply (idx _).trans
    rw [Nat.add_right_comm]
    exact Nat.add_modulus_modEq_iff.mpr (idx _).symm
  · intro x y h
    apply short_step (bd _) (by omega : 1 < c) (bd _)
    apply coord_step co (idx _) (idx _)
    rw [Nat.add_right_comm]
    exact h.add_right o
  · intro x e
    have hx := (idx x).symm
    rcases e with e | e
    · left
      apply Nat.ModEq.add_right_cancel' o
      rw [e, Nat.mul_zero] at hx
      rw [show b-2+o = c by unfold o; omega]
      exact hx.trans Nat.modulus_modEq_zero.symm
    · right
      apply Nat.ModEq.add_right_cancel' o
      rw [e] at hx
      rw [show b-1+o = 1+c by unfold o; omega]
      exact Nat.modEq_add_modulus_iff.mpr (hx.trans (spec 1).2)

/-- All vertices lie below 4c. -/
def level (c x : ℕ) := if x < c then 0 else if x < 2*c then 1 else
  if x < 3*c then 2 else 3

lemma level_step (h : x+c < 4*c) : level c (x+c) = level c x + 1 := by
  unfold level
  split_ifs <;> omega

/-- At an exceptional column only levels 0, 1, 2 occur. -/
lemma three_levels (hb : 5 ≤ b) (ha : b+4 ≤ c)
    (hx : x < 2*(b+c)-2) (e : x ≡ b-2 [MOD c] ∨ x ≡ b-1 [MOD c]) :
    (level c x = 0 ∧ b-2 ≤ x ∧ x ≤ b-1) ∨ level c x = 1 ∨
    (level c x = 2 ∧ b-2+2*c ≤ x ∧ x ≤ b-1+2*c) := by
  obtain ⟨r, hr, he⟩ : ∃ r, (r = b-2 ∨ r = b-1) ∧ x ≡ r [MOD c] :=
    e.elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
  have small : r < c := by omega
  unfold level
  split
  · have := he.eq_of_lt_of_lt (by omega) small
    omega
  split
  · omega
  have he' := (Nat.sub_modulus_modEq_iff (by omega : c ≤ x)).mpr he
  have he'' := (Nat.sub_modulus_modEq_iff (by omega : c ≤ x-c)).mpr he'
  split
  · have := he''.eq_of_lt_of_lt (by omega) small
    omega
  · have he''' := (Nat.sub_modulus_modEq_iff (by omega : c ≤ x-c-c)).mpr he''
    have := he'''.eq_of_lt_of_lt (by omega) small
    omega

/-- Orient every nonvertical edge in step order. The four displacements
are minus (c-b), b, b+c and b+2c. -/
def Across (b c x y : ℕ) : Prop :=
  y+c = x+b ∨ y = x+b ∨ y = x+b+c ∨ y = x+b+2*c

lemma Across.residue (e : Across b c x y) : x+b ≡ y [MOD c] := by
  rcases e with h | h | h | h
  · rw [← h]
    exact Nat.add_modulus_modEq_iff.mpr .rfl
  · rw [h]
  · rw [h]
    exact Nat.modEq_add_modulus_iff.mpr .rfl
  · rw [h]
    exact Nat.modEq_add_mul_modulus_iff.mpr .rfl

lemma end_levels (hb : 5 ≤ b) (ha : b+4 ≤ c) (hg : c+3 ≤ 2*b)
    (hx : x < 2*(b+c)-2) (hy : y < 2*(b+c)-2) (e : Across b c x y) :
    ((x ≡ b-2 [MOD c] ∨ x ≡ b-1 [MOD c]) →
      level c x ≤ 2 ∧ (level c x = 2 → level c y = 2)) ∧
    ((y ≡ b-2 [MOD c] ∨ y ≡ b-1 [MOD c]) →
      level c y ≤ 2 ∧ (level c y = 0 → level c x = 0)) := by
  unfold Across at e
  constructor
  · intro he
    have h := three_levels hb ha hx he
    refine ⟨by omega, fun top => ?_⟩
    have : 2*c ≤ y ∧ y < 3*c := by omega
    unfold level
    split_ifs <;> omega
  · intro he
    have h := three_levels hb ha hy he
    refine ⟨by omega, fun bot => ?_⟩
    have : x < c := by omega
    exact ite_eq_left this

end FibonacciTailDistanceGraphs.Threshold
