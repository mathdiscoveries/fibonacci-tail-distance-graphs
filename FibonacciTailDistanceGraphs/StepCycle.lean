module

public import Mathlib.Data.Nat.ModEq

@[expose] public section

namespace FibonacciTailDistanceGraphs.Threshold

variable {b n x y : ℕ}

/-- The representative after a step of length less than the modulus. -/
lemma short_step (hx : x < n) (hb : b < n) (hy : y < n)
    (h : x + b ≡ y [MOD n]) : x + b = y ∨ x + b = y + n := by
  by_cases e : x + b < n
  · exact .inl (h.eq_of_lt_of_lt e hy)
  · have t := (Nat.sub_modulus_modEq_iff (by omega : n ≤ x + b)).mpr h
    have := t.eq_of_lt_of_lt (by omega) hy
    omega

/-- Coordinates along the step-b cycle, with zero at residue zero. -/
lemma coordinates (co : b.Coprime n) (hn : 0 < n) :
    ∃ I : ℕ → ℕ, ∀ x, I x < n ∧ b * I x ≡ x [MOD n] := by
  apply Classical.axiomOfChoice (β := fun _ : ℕ => ℕ) (r := fun z i => i < n ∧ b * i ≡ z [MOD n])
  intro z
  obtain ⟨k, hk, hz⟩ := Nat.chineseRemainder co 0 z
  obtain ⟨i, rfl⟩ := Nat.modEq_zero_iff_dvd.mp hk
  exact ⟨i % n, Nat.mod_lt _ hn, ((Nat.mod_modEq i n).mul_left b).trans hz⟩

lemma coord_step (co : b.Coprime n) {i j : ℕ}
    (hx : b * i ≡ x [MOD n]) (hy : b * j ≡ y [MOD n])
    (h : x + b ≡ y [MOD n]) : i + 1 ≡ j [MOD n] := by
  apply Nat.ModEq.cancel_left_of_coprime co.symm
  rw [Nat.mul_succ]
  exact ((hx.add_right b).trans h).trans hy.symm

lemma coord_pos (hx : 0 < x) (hu : x < n) {i : ℕ}
    (hi : b * i ≡ x [MOD n]) : 0 < i := by
  by_contra! he
  have hh : i = 0 := by omega
  rw [hh, Nat.mul_zero] at hi
  have := hi.eq_of_lt_of_lt (by omega) hu
  omega

/-- Deleting residue zero leaves a path. Adjacent remaining coordinates
differ by one without wraparound, so their parities differ. -/
lemma path_parity (co : b.Coprime n) {i j : ℕ} (hi : i < n)
    (hy : 0 < y) (hy' : y < n)
    (ix : b * i ≡ x [MOD n]) (iy : b * j ≡ y [MOD n]) (hj : j < n)
    (h : x + b ≡ y [MOD n]) : i % 2 ≠ j % 2 := by
  have := coord_pos hy hy' iy
  have := short_step hi (by omega : 1 < n) hj (coord_step co ix iy h)
  omega

/-- Encode the two parity bits by one of four colors. -/
def bits (i j : ℕ) : Fin 4 := ⟨2 * (i % 2) + j % 2, by omega⟩

lemma bits_eq {i j u v : ℕ} (e : bits i j = bits u v) :
    i % 2 = u % 2 ∧ j % 2 = v % 2 := by
  have := congrArg Fin.val e
  change 2 * (i % 2) + j % 2 = 2 * (u % 2) + v % 2 at this
  omega

/-- Construct a coloring for every odd gap and both even gaps b and 2d-b. -/
theorem even_construction (b d : ℕ) (hb : b % 2 = 0)
    (hd : 1 < d) (co : b.Coprime d) :
    ∃ C : ℕ → Fin 4, ∀ x y, x < 2*d-2 → y < 2*d-2 →
      (x % 2 ≠ y % 2 ∨ y = x + b ∨ y + b = x + 2*d) → C x ≠ C y := by
  have co' : (b / 2).Coprime d := co.of_dvd_left ⟨2, by omega⟩
  obtain ⟨I, hI⟩ := coordinates co' (by omega)
  let p := fun x : ℕ => x / 2 + 1
  refine ⟨fun x => bits x (I (p x)), ?_⟩
  intro x y hx hy gap he
  obtain ⟨ep, ei⟩ := bits_eq he
  have hpx : 0 < p x ∧ p x < d := by unfold p; omega
  have hpy : 0 < p y ∧ p y < d := by unfold p; omega
  rcases gap with odd | left | right
  · exact odd ep
  · exact path_parity co' (hI (p x)).1 hpy.1 hpy.2 (hI (p x)).2 (hI (p y)).2
      (hI (p y)).1 (by rw [show p x + b / 2 = p y by unfold p; omega]) ei
  · apply path_parity co' (hI (p y)).1 hpx.1 hpx.2 (hI (p y)).2 (hI (p x)).2
      (hI (p x)).1 _ ei.symm
    rw [show p y + b / 2 = p x + d by unfold p; omega]
    exact Nat.add_modulus_modEq_iff.mpr .rfl

end FibonacciTailDistanceGraphs.Threshold
