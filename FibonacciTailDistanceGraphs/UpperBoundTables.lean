module

public import FibonacciTailDistanceGraphs.Defs
public import FibonacciTailDistanceGraphs.LowerBoundFour
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace FibonacciTailDistanceGraphs

/-!
# Explicit Table Upper Bounds (`χ ≤ 5` for `m ≥ 4`, `χ ≤ 6` for `m ≥ 2`)

Using the exact identity `F_j · φ = F_{j+1} - ψ^j` and the tail bounds
`6 |ψ|^j ≤ 6 |ψ|^4 < 1` (`j ≥ 4`) and `3 |ψ|^j ≤ 3 |ψ|^3 < 1` (`j ≥ 3`), every
Fibonacci shift `n ↦ n + F_j` moves `(n mod 2, ⌊g n φ⌋ mod M)` by one of finitely
many quotient transitions, all of which strictly change the colors in `tableFive`
(`g = 6, M = 12`) and `tableSix` (`g = 3, M = 6`).
-/

private lemma sqrt5_bounds : (223 : ℝ) / 100 < Real.sqrt 5 ∧ Real.sqrt 5 < (224 : ℝ) / 100 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma phi_add_psi : phi + psi = 1 := by
  unfold phi psi; ring

private lemma psi_sq : psi ^ 2 = psi + 1 := by
  unfold psi
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

private lemma psi_neg : psi < 0 := by
  unfold psi
  have h1 := sqrt5_bounds.1
  linarith

private lemma abs_psi_bounds : (615 : ℝ) / 1000 < |psi| ∧ |psi| < (62 : ℝ) / 100 := by
  have hneg : psi < 0 := psi_neg
  rw [abs_of_neg hneg]
  unfold psi
  have ⟨h1, h2⟩ := sqrt5_bounds
  constructor <;> linarith

private lemma six_mul_abs_psi_pow_lt_one {j : ℕ} (hj : 4 ≤ j) :
    6 * |psi| ^ j < 1 := by
  have hnonneg : 0 ≤ |psi| := abs_nonneg psi
  have hle1 : |psi| ≤ 1 := by linarith [abs_psi_bounds.2]
  have hpow : |psi| ^ j ≤ |psi| ^ 4 := pow_le_pow_of_le_one hnonneg hle1 hj
  have hlt : |psi| < (62 : ℝ) / 100 := abs_psi_bounds.2
  have h2 : |psi| ^ 2 < ((62 : ℝ) / 100) ^ 2 := by nlinarith
  have h4 : |psi| ^ 4 < ((62 : ℝ) / 100) ^ 4 := by nlinarith
  linarith [show (6 : ℝ) * ((62 : ℝ) / 100) ^ 4 < 1 by norm_num]

private lemma three_mul_abs_psi_pow_lt_one {j : ℕ} (hj : 3 ≤ j) :
    3 * |psi| ^ j < 1 := by
  have hnonneg : 0 ≤ |psi| := abs_nonneg psi
  have hle1 : |psi| ≤ 1 := by linarith [abs_psi_bounds.2]
  have hpow : |psi| ^ j ≤ |psi| ^ 3 := pow_le_pow_of_le_one hnonneg hle1 hj
  have hlt : |psi| < (62 : ℝ) / 100 := abs_psi_bounds.2
  have h2 : |psi| ^ 2 < ((62 : ℝ) / 100) ^ 2 := by nlinarith
  have h3 : |psi| ^ 3 < ((62 : ℝ) / 100) ^ 3 := by nlinarith
  linarith [show (3 : ℝ) * ((62 : ℝ) / 100) ^ 3 < 1 by norm_num]

theorem fib_mul_phi_eq (j : ℕ) :
    (Nat.fib j : ℝ) * phi = (Nat.fib (j + 1) : ℝ) - psi ^ j := by
  match j with
  | 0 => simp
  | 1 =>
    have h1 : Nat.fib 1 = 1 := rfl
    have h2 : Nat.fib (1 + 1) = 1 := rfl
    rw [h1, h2]
    simp only [Nat.cast_one, one_mul, pow_one]
    linarith [phi_add_psi]
  | j + 2 =>
    have ih0 := fib_mul_phi_eq j
    have ih1 := fib_mul_phi_eq (j + 1)
    have hf1 : (Nat.fib (j + 2) : ℝ) = (Nat.fib j : ℝ) + (Nat.fib (j + 1) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    have hf2 : (Nat.fib (j + 3) : ℝ) = (Nat.fib (j + 1) : ℝ) + (Nat.fib (j + 2) : ℝ) := by
      exact_mod_cast Nat.fib_add_two
    have hp1 : psi ^ (j + 1) = psi ^ j * psi := by ring
    have hp2 : psi ^ (j + 2) = psi ^ j * psi ^ 2 := by ring
    rw [hf1, hf2, hp2, psi_sq]
    rw [hp1] at ih1
    nlinarith

private lemma psi_pow_sign (j : ℕ) :
    (j % 2 = 0 → 0 < psi ^ j) ∧ (j % 2 = 1 → psi ^ j < 0) := by
  induction j with
  | zero =>
    exact ⟨fun _ => by norm_num, fun h => by omega⟩
  | succ k ih =>
    have hneg : psi < 0 := psi_neg
    constructor
    · intro hev
      have hodd : k % 2 = 1 := by omega
      have hk := ih.2 hodd
      rw [pow_succ]
      nlinarith
    · intro hodd
      have hev : k % 2 = 0 := by omega
      have hk := ih.1 hev
      rw [pow_succ]
      nlinarith

private lemma floor_add_sub_pos_eps (x : ℝ) (K : ℤ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Int.floor (x + ((K : ℝ) - ε)) = Int.floor x + K - 1 ∨
    Int.floor (x + ((K : ℝ) - ε)) = Int.floor x + K := by
  have hshift : Int.floor (x + ((K : ℝ) - ε)) = Int.floor (x - ε) + K := by
    have : x + ((K : ℝ) - ε) = (x - ε) + (K : ℝ) := by ring
    rw [this, Int.floor_add_intCast]
  rw [hshift]
  have hle : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases hmid : (Int.floor x : ℝ) ≤ x - ε
  · right
    have heq : Int.floor (x - ε) = Int.floor x := by
      rw [Int.floor_eq_iff]
      exact ⟨hmid, by linarith⟩
    omega
  · left
    have heq : Int.floor (x - ε) = Int.floor x - 1 := by
      rw [Int.floor_eq_iff]
      push Not at hmid
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

private lemma floor_add_add_pos_eps (x : ℝ) (K : ℤ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    Int.floor (x + ((K : ℝ) + ε)) = Int.floor x + K ∨
    Int.floor (x + ((K : ℝ) + ε)) = Int.floor x + K + 1 := by
  have hshift : Int.floor (x + ((K : ℝ) + ε)) = Int.floor (x + ε) + K := by
    have : x + ((K : ℝ) + ε) = (x + ε) + (K : ℝ) := by ring
    rw [this, Int.floor_add_intCast]
  rw [hshift]
  have hle : (Int.floor x : ℝ) ≤ x := Int.floor_le x
  have hlt : x < (Int.floor x : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases hmid : x + ε < (Int.floor x : ℝ) + 1
  · left
    have heq : Int.floor (x + ε) = Int.floor x := by
      rw [Int.floor_eq_iff]
      exact ⟨by linarith, hmid⟩
    omega
  · right
    have heq : Int.floor (x + ε) = Int.floor x + 1 := by
      rw [Int.floor_eq_iff]
      push Not at hmid
      exact ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

private lemma fib_mod_two_add_three (j : ℕ) :
    Nat.fib (j + 3) % 2 = Nat.fib j % 2 := by
  have h1 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
  have h2 : Nat.fib (j + 2) = Nat.fib j + Nat.fib (j + 1) := Nat.fib_add_two
  omega

private lemma fib_mod_two_periodic (j : ℕ) :
    Nat.fib j % 2 = Nat.fib (j % 3) % 2 := by
  induction j using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < 3
    · rw [Nat.mod_eq_of_lt h]
    · have hsub : n = (n - 3) + 3 := by omega
      rw [hsub, fib_mod_two_add_three, ih (n - 3) (by omega)]
      have hmod : (n - 3) % 3 = ((n - 3) + 3) % 3 := by omega
      rw [hmod]

private lemma fib_pair_mod_two (j : ℕ) :
    (j % 3 = 0 → Nat.fib j % 2 = 0 ∧ Nat.fib (j + 1) % 2 = 1) ∧
    (j % 3 = 1 → Nat.fib j % 2 = 1 ∧ Nat.fib (j + 1) % 2 = 1) ∧
    (j % 3 = 2 → Nat.fib j % 2 = 1 ∧ Nat.fib (j + 1) % 2 = 0) := by
  have h0 := fib_mod_two_periodic j
  have h1 := fib_mod_two_periodic (j + 1)
  refine ⟨?_, ?_, ?_⟩
  · intro hm
    have hm1 : (j + 1) % 3 = 1 := by omega
    rw [h0, h1, hm, hm1]; decide
  · intro hm
    have hm1 : (j + 1) % 3 = 2 := by omega
    rw [h0, h1, hm, hm1]; decide
  · intro hm
    have hm1 : (j + 1) % 3 = 0 := by omega
    rw [h0, h1, hm, hm1]; decide

private lemma nat_cast_zmod2_of_mod {a r : ℕ} (h : a % 2 = r) :
    (a : ZMod 2) = (r : ZMod 2) := by
  have ha : a = 2 * (a / 2) + r := by omega
  conv_lhs => rw [ha]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2]
  ring

private lemma six_mul_nat_cast_zmod12_of_mod {a r : ℕ} (h : a % 2 = r) :
    6 * (a : ZMod 12) = 6 * (r : ZMod 12) := by
  have ha : a = 2 * (a / 2) + r := by omega
  conv_lhs => rw [ha]
  push_cast
  have h12 : (12 : ZMod 12) = 0 := by decide
  calc 6 * (2 * ((a / 2 : ℕ) : ZMod 12) + (r : ZMod 12))
      = 12 * ((a / 2 : ℕ) : ZMod 12) + 6 * (r : ZMod 12) := by ring
    _ = 6 * (r : ZMod 12) := by rw [h12]; ring

private lemma three_mul_nat_cast_zmod6_of_mod {a r : ℕ} (h : a % 2 = r) :
    3 * (a : ZMod 6) = 3 * (r : ZMod 6) := by
  have ha : a = 2 * (a / 2) + r := by omega
  conv_lhs => rw [ha]
  push_cast
  have h6 : (6 : ZMod 6) = 0 := by decide
  calc 3 * (2 * ((a / 2 : ℕ) : ZMod 6) + (r : ZMod 6))
      = 6 * ((a / 2 : ℕ) : ZMod 6) + 3 * (r : ZMod 6) := by ring
    _ = 3 * (r : ZMod 6) := by rw [h6]; ring

private lemma tableFive_same_parity_ok :
    ∀ (p : ZMod 2) (k : ZMod 12),
      tableFive p k ≠ tableFive p (k + 5) ∧
      tableFive p k ≠ tableFive p (k + 6) ∧
      tableFive p k ≠ tableFive p (k + 7) := by
  decide

private lemma tableFive_opp_parity_ok :
    ∀ (p : ZMod 2) (k : ZMod 12),
      tableFive p k ≠ tableFive (p + 1) k ∧
      tableFive p k ≠ tableFive (p + 1) (k + 1) ∧
      tableFive p k ≠ tableFive (p + 1) (k + 5) ∧
      tableFive p k ≠ tableFive (p + 1) (k + 6) ∧
      tableFive p k ≠ tableFive (p + 1) (k + 7) ∧
      tableFive p k ≠ tableFive (p + 1) (k + 11) := by
  decide

private lemma tableSix_opp_parity_ok :
    ∀ (p : ZMod 2) (k1 k2 : ZMod 6),
      tableSix p k1 ≠ tableSix (p + 1) k2 := by
  decide

private lemma tableSix_same_parity_ok :
    ∀ (p : ZMod 2) (k : ZMod 6),
      tableSix p k ≠ tableSix p (k + 2) ∧
      tableSix p k ≠ tableSix p (k + 3) ∧
      tableSix p k ≠ tableSix p (k + 4) := by
  decide

private lemma fiveColoring_shift_ne (n : ℤ) {j : ℕ} (hj : 4 ≤ j) :
    fiveColoring n ≠ fiveColoring (n + (Nat.fib j : ℤ)) := by
  unfold fiveColoring
  have hreal :
      6 * ((n + (Nat.fib j : ℤ) : ℤ) : ℝ) * phi =
      6 * (n : ℝ) * phi + (((6 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) - 6 * psi ^ j) := by
    have hf := fib_mul_phi_eq j
    push_cast
    linarith
  have hbound : 6 * |psi| ^ j < 1 := six_mul_abs_psi_pow_lt_one hj
  have habs : |6 * psi ^ j| = 6 * |psi| ^ j := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_pow]
  have hmod2_cases : j % 2 = 0 ∨ j % 2 = 1 := by omega
  have hmod3_cases : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2 := by omega
  have hpair := fib_pair_mod_two j
  have hsign := psi_pow_sign j
  set p : ZMod 2 := (n : ZMod 2)
  set k : ZMod 12 := (Int.floor (6 * (n : ℝ) * phi) : ZMod 12)
  rw [hreal]
  rcases hmod2_cases with hev | hodd
  · -- j even: 0 < 6 * psi^j < 1, floor shifts by 6*F_{j+1} - 1 or 6*F_{j+1}
    have hpos : 0 < 6 * psi ^ j := by linarith [hsign.1 hev]
    have hlt1 : 6 * psi ^ j < 1 := by
      rw [← abs_of_pos hpos, habs]; exact hbound
    have hfl := floor_add_sub_pos_eps (6 * (n : ℝ) * phi) (6 * (Nat.fib (j + 1) : ℤ))
      (6 * psi ^ j) hpos hlt1
    rcases hmod3_cases with h30 | h31 | h32
    · -- j % 6 = 0: F_j even, F_{j+1} odd -> Δp = 0, Δk ∈ {5, 6}
      have ⟨hfj, hfj1⟩ := hpair.1 h30
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 6 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        have : k + 6 - 1 = k + 5 := by ring
        rw [this]; exact (tableFive_same_parity_ok p k).1
      · rw [hfl2]; push_cast; rw [hk_base]
        exact (tableFive_same_parity_ok p k).2.1
    · -- j % 6 = 4: F_j odd, F_{j+1} odd -> Δp = 1, Δk ∈ {5, 6}
      have ⟨hfj, hfj1⟩ := hpair.2.1 h31
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p + 1 := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 6 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        have : k + 6 - 1 = k + 5 := by ring
        rw [this]; exact (tableFive_opp_parity_ok p k).2.2.1
      · rw [hfl2]; push_cast; rw [hk_base]
        exact (tableFive_opp_parity_ok p k).2.2.2.1
    · -- j % 6 = 2: F_j odd, F_{j+1} even -> Δp = 1, Δk ∈ {11, 0}
      have ⟨hfj, hfj1⟩ := hpair.2.2 h32
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p + 1 := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 0 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        have : k + 0 - 1 = k + 11 := by
          have h12 : (12 : ZMod 12) = 0 := by decide
          calc k + 0 - 1 = k - 1 + 12 := by rw [h12]; ring
            _ = k + 11 := by ring
        rw [this]; exact (tableFive_opp_parity_ok p k).2.2.2.2.2
      · rw [hfl2]; push_cast; rw [hk_base]; simp only [add_zero]
        exact (tableFive_opp_parity_ok p k).1
  · -- j odd: 0 < -(6 * psi^j) < 1, floor shifts by 6*F_{j+1} or 6*F_{j+1} + 1
    have hpos : 0 < -(6 * psi ^ j) := by linarith [hsign.2 hodd]
    have hlt1 : -(6 * psi ^ j) < 1 := by
      have : |6 * psi ^ j| = -(6 * psi ^ j) := abs_of_neg (by linarith)
      linarith
    have hrew : ((6 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) - 6 * psi ^ j =
        ((6 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) + -(6 * psi ^ j) := by ring
    rw [hrew]
    have hfl := floor_add_add_pos_eps (6 * (n : ℝ) * phi) (6 * (Nat.fib (j + 1) : ℤ))
      (-(6 * psi ^ j)) hpos hlt1
    rcases hmod3_cases with h30 | h31 | h32
    · -- j % 6 = 3: F_j even, F_{j+1} odd -> Δp = 0, Δk ∈ {6, 7}
      have ⟨hfj, hfj1⟩ := hpair.1 h30
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 6 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        exact (tableFive_same_parity_ok p k).2.1
      · rw [hfl2]; push_cast; rw [hk_base]
        have : k + 6 + 1 = k + 7 := by ring
        rw [this]; exact (tableFive_same_parity_ok p k).2.2
    · -- j % 6 = 1: F_j odd, F_{j+1} odd -> Δp = 1, Δk ∈ {6, 7}
      have ⟨hfj, hfj1⟩ := hpair.2.1 h31
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p + 1 := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 6 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        exact (tableFive_opp_parity_ok p k).2.2.2.1
      · rw [hfl2]; push_cast; rw [hk_base]
        have : k + 6 + 1 = k + 7 := by ring
        rw [this]; exact (tableFive_opp_parity_ok p k).2.2.2.2.1
    · -- j % 6 = 5: F_j odd, F_{j+1} even -> Δp = 1, Δk ∈ {0, 1}
      have ⟨hfj, hfj1⟩ := hpair.2.2 h32
      have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p + 1 := by
        push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
      have hk_base : 6 * ((Nat.fib (j + 1) : ℕ) : ZMod 12) = 0 := by
        rw [six_mul_nat_cast_zmod12_of_mod hfj1]; decide
      rw [hp_eq]
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]; simp only [add_zero]
        exact (tableFive_opp_parity_ok p k).1
      · rw [hfl2]; push_cast; rw [hk_base]
        have : k + 0 + 1 = k + 1 := by ring
        rw [this]; exact (tableFive_opp_parity_ok p k).2.1

theorem fiveColoring_isProper (m : ℕ) (hm : 4 ≤ m) :
    IsProperFibTailColoring m 5 fiveColoring := by
  intro x y ⟨j, hmj, hjd⟩
  have hj : 4 ≤ j := by omega
  rcases abs_cases (x - y) with ⟨habs, _⟩ | ⟨habs, _⟩
  · have hx : x = y + (Nat.fib j : ℤ) := by linarith
    rw [hx]
    exact (fiveColoring_shift_ne y hj).symm
  · have hy : y = x + (Nat.fib j : ℤ) := by linarith
    rw [hy]
    exact fiveColoring_shift_ne x hj

theorem exact_five_colors_of_ge_four (m : ℕ) (hm : 4 ≤ m) :
    FibTailColorable m 5 ∧ ¬ FibTailColorable m 4 :=
  ⟨⟨fiveColoring, fiveColoring_isProper m hm⟩, not_four_colorable m (by omega)⟩

private lemma sixColoring_shift_ne (n : ℤ) {j : ℕ} (hj : 2 ≤ j) :
    sixColoring n ≠ sixColoring (n + (Nat.fib j : ℤ)) := by
  unfold sixColoring
  have hpair := fib_pair_mod_two j
  set p : ZMod 2 := (n : ZMod 2)
  set k : ZMod 6 := (Int.floor (3 * (n : ℝ) * phi) : ZMod 6)
  by_cases h30 : j % 3 = 0
  · -- F_j even -> j ≥ 3, F_{j+1} odd -> Δp = 0, Δk ∈ {2, 3, 4}
    have hj3 : 3 ≤ j := by omega
    have ⟨hfj, hfj1⟩ := hpair.1 h30
    have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p := by
      push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
    have hk_base : 3 * ((Nat.fib (j + 1) : ℕ) : ZMod 6) = 3 := by
      rw [three_mul_nat_cast_zmod6_of_mod hfj1]; decide
    have hreal :
        3 * ((n + (Nat.fib j : ℤ) : ℤ) : ℝ) * phi =
        3 * (n : ℝ) * phi + (((3 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) - 3 * psi ^ j) := by
      have hf := fib_mul_phi_eq j
      push_cast
      linarith
    have hbound : 3 * |psi| ^ j < 1 := three_mul_abs_psi_pow_lt_one hj3
    have habs : |3 * psi ^ j| = 3 * |psi| ^ j := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
    have hsign := psi_pow_sign j
    rw [hp_eq, hreal]
    rcases (by omega : j % 2 = 0 ∨ j % 2 = 1) with hev | hodd
    · have hpos : 0 < 3 * psi ^ j := by linarith [hsign.1 hev]
      have hlt1 : 3 * psi ^ j < 1 := by rw [← abs_of_pos hpos, habs]; exact hbound
      have hfl := floor_add_sub_pos_eps (3 * (n : ℝ) * phi) (3 * (Nat.fib (j + 1) : ℤ))
        (3 * psi ^ j) hpos hlt1
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        have : k + 3 - 1 = k + 2 := by ring
        rw [this]; exact (tableSix_same_parity_ok p k).1
      · rw [hfl2]; push_cast; rw [hk_base]
        exact (tableSix_same_parity_ok p k).2.1
    · have hpos : 0 < -(3 * psi ^ j) := by linarith [hsign.2 hodd]
      have hlt1 : -(3 * psi ^ j) < 1 := by
        have : |3 * psi ^ j| = -(3 * psi ^ j) := abs_of_neg (by linarith)
        linarith
      have hrew : ((3 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) - 3 * psi ^ j =
          ((3 * (Nat.fib (j + 1) : ℤ) : ℤ) : ℝ) + -(3 * psi ^ j) := by ring
      rw [hrew]
      have hfl := floor_add_add_pos_eps (3 * (n : ℝ) * phi) (3 * (Nat.fib (j + 1) : ℤ))
        (-(3 * psi ^ j)) hpos hlt1
      rcases hfl with hfl1 | hfl2
      · rw [hfl1]; push_cast; rw [hk_base]
        exact (tableSix_same_parity_ok p k).2.1
      · rw [hfl2]; push_cast; rw [hk_base]
        have : k + 3 + 1 = k + 4 := by ring
        rw [this]; exact (tableSix_same_parity_ok p k).2.2
  · -- F_j odd -> parity flips, and tableSix uses disjoint colors for even vs odd parity
    have hfj : Nat.fib j % 2 = 1 := by
      rcases (by omega : j % 3 = 1 ∨ j % 3 = 2) with h31 | h32
      · exact (hpair.2.1 h31).1
      · exact (hpair.2.2 h32).1
    have hp_eq : ((n + (Nat.fib j : ℤ) : ℤ) : ZMod 2) = p + 1 := by
      push_cast; rw [nat_cast_zmod2_of_mod hfj]; simp [p]
    rw [hp_eq]
    exact tableSix_opp_parity_ok p k _

theorem sixColoring_isProper (m : ℕ) (hm : 2 ≤ m) :
    IsProperFibTailColoring m 6 sixColoring := by
  intro x y ⟨j, hmj, hjd⟩
  have hj : 2 ≤ j := by omega
  rcases abs_cases (x - y) with ⟨habs, _⟩ | ⟨habs, _⟩
  · have hx : x = y + (Nat.fib j : ℤ) := by linarith
    rw [hx]
    exact (sixColoring_shift_ne y hj).symm
  · have hy : y = x + (Nat.fib j : ℤ) := by linarith
    rw [hy]
    exact sixColoring_shift_ne x hj

end FibonacciTailDistanceGraphs
