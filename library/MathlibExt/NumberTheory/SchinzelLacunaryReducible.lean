/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Tactic

/-!
# Schinzel's reducible lacunary polynomial family

## References

* M. Filaseta, [*The Theory of Irreducible Polynomials II*](https://people.math.sc.edu/filaseta/gradcourses/Math788GDescription.pdf),
  MATH 788G, Spring 2003, course description, item 2 (Schinzel's example).
-/

namespace Polynomial

private noncomputable abbrev A : ℤ[X] := 5 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 6 +
    8 * X ^ 5 + 9 * X ^ 3 + 6 * X ^ 2 + 8 * X + 3

-- A cyclotomic divisor found at exponent r works on its whole congruence class.
private theorem progression {g : ℤ[X]} {n d r : ℕ} (hn : n % d = r)
    (hg : g ∣ X ^ d - 1) (hr : g ∣ A * X ^ r + 12) : g ∣ A * X ^ n + 12 := by
  have H := hg.trans (sub_one_dvd_pow_sub_one (X ^ d) (n / d))
  have E : n = d * (n / d) + r := by rw [← hn, Nat.div_add_mod]
  conv_rhs => rw [E, pow_add, pow_mul]
  have e : A * ((X ^ d) ^ (n / d) * X ^ r) + 12 = A * X ^ r * ((X ^ d) ^ (n / d) -
      1) + (A * X ^ r + 12) := by
    ring
  rw [e]; exact dvd_add (dvd_mul_of_dvd_right H _) hr

private theorem proper {n : ℕ} {g : ℤ[X]} (hg : 0 < g.natDegree ∧ g.natDegree < 9)
    (hd : g ∣ A * X ^ n + 12) : ¬Irreducible (A * X ^ n + 12) := by
  have hA : A.natDegree = 9 := by unfold A; compute_degree!
  have ha : A ≠ 0 := by intro e; simp [e] at hA
  have degree : (A * X ^ n + 12).natDegree = 9 + n := by
    change (A * X ^ n + C (12 : ℤ)).natDegree = _
    rw [natDegree_add_C, natDegree_mul ha (pow_ne_zero _ X_ne_zero), hA, natDegree_X_pow]
  intro H; obtain ⟨q, hq⟩ := hd
  rcases H.isUnit_or_isUnit hq with h | h
  · have := natDegree_eq_zero_of_isUnit h; omega
  · rw [hq, natDegree_mul (by intro e; simp [e] at hg) h.ne_zero,
      natDegree_eq_zero_of_isUnit h] at degree; omega

/-- **Schinzel's reducible lacunary family.** For every nonnegative $n$, the polynomial
$(5X^9+6X^8+3X^6+8X^5+9X^3+6X^2+8X+3)X^n+12$ is reducible over the integers.

Source: M. Filaseta, [*The Theory of Irreducible Polynomials
II*](https://people.math.sc.edu/filaseta/gradcourses/Math788GDescription.pdf), Spring 2003 course
description, item 2, attributed there to Schinzel and stated without proof; the argument here is
derived. -/
public theorem schinzel_lacunary_reducible (n : ℕ) :
    ¬Irreducible ((5 * X ^ 9 + 6 * X ^ 8 + 3 * X ^ 6 + 8 * X ^ 5 + 9 * X ^ 3 +
        6 * X ^ 2 + 8 * X + 3) * X ^ n + 12 : ℤ[X]) := by
  change ¬Irreducible (A * X ^ n + 12)
  by_cases h2 : n % 2 = 0
  · apply proper (g := X + 1)
      (by have e : (X + 1 : ℤ[X]).natDegree = 1 := by compute_degree!
          omega) (progression h2 ?_ ?_)
    · exact ⟨X - 1, by ring⟩
    · exact ⟨5 * X ^ 8 + X ^ 7 - X ^ 6 + 4 * X ^ 5 + 4 * X ^ 4 - 4 * X ^ 3 +
        13 * X ^ 2 - 7 * X + 15, by unfold A; ring⟩
  by_cases h3 : n % 3 = 2
  · apply proper (g := X ^ 2 + X + 1)
      (by have e : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
          omega) (progression h3 ?_ ?_)
    · exact ⟨X - 1, by ring⟩
    · exact ⟨5 * X ^ 9 + X ^ 8 - 6 * X ^ 7 + 8 * X ^ 6 + 6 * X ^ 5 - 14 * X ^ 4 +
        17 * X ^ 3 + 3 * X ^ 2 - 12 * X + 12, by unfold A; ring⟩
  by_cases h4 : n % 4 = 1
  · apply proper (g := X ^ 2 + 1)
      (by have e : (X ^ 2 + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
          omega) (progression h4 ?_ ?_)
    · exact ⟨X ^ 2 - 1, by ring⟩
    · exact ⟨5 * X ^ 8 + 6 * X ^ 7 - 5 * X ^ 6 - 3 * X ^ 5 + 13 * X ^ 4 + 3 * X ^ 3 -
        4 * X ^ 2 + 3 * X + 12, by unfold A; ring⟩
  by_cases h6 : n % 6 = 1
  · apply proper (g := X ^ 2 - X + 1)
      (by have e : (X ^ 2 - X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
          omega) (progression h6 ?_ ?_)
    · exact ⟨X ^ 4 + X ^ 3 - X - 1, by ring⟩
    · exact ⟨5 * X ^ 8 + 11 * X ^ 7 + 6 * X ^ 6 - 2 * X ^ 5 + 2 * X ^ 3 + 11 * X ^ 2 +
        15 * X + 12, by unfold A; ring⟩
  have h12 : n % 12 = 3 := by
    have H (d : ℕ) (hd : d ∣ 12) : n % 12 % d = n % d := Nat.mod_mod_of_dvd _ hd
    have e₂ := H 2 (by decide); have e₃ := H 3 (by decide)
    have e₄ := H 4 (by decide); have e₆ := H 6 (by decide)
    generalize he : n % 12 = r at *
    have hr : r < 12 := he ▸ Nat.mod_lt _ (by decide)
    interval_cases r <;> norm_num at * <;> omega
  apply proper (g := X ^ 4 - X ^ 2 + 1)
    (by have e : (X ^ 4 - X ^ 2 + 1 : ℤ[X]).natDegree = 4 := by compute_degree!
        omega) (progression h12 ?_ ?_)
  · exact ⟨X ^ 8 + X ^ 6 - X ^ 2 - 1, by ring⟩
  · exact ⟨5 * X ^ 8 + 6 * X ^ 7 + 5 * X ^ 6 + 9 * X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 +
      12 * X ^ 2 + 12, by unfold A; ring⟩

end Polynomial
