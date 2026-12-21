/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import MathlibExt.Algebra.Polynomial.ZeroOneFourthComposition

/-! # Tests for fourth compositions of zero-one polynomials -/

namespace MathlibExtTest.ZeroOneFourthComposition

open Polynomial MathlibExt.Algebra.PalindromicZeroOneWanted

private theorem zeroOne_cyclotomic_two : IsZeroOnePoly (cyclotomic 2 ℤ) := by
  intro i
  rcases i with _ | _ | i <;> simp [cyclotomic_two, coeff_X, coeff_one]

private theorem zeroOne_cyclotomic_three : IsZeroOnePoly (cyclotomic 3 ℤ) := by
  intro i
  rcases i with _ | _ | _ | i <;> simp [cyclotomic_three, coeff_X_pow, coeff_X, coeff_one]

-- Degree one is allowed. Substituting into X + 1 gives the irreducible Φ₄ and Φ₈.
example : Irreducible ((cyclotomic 2 ℤ).comp (X ^ 4)) := by
  have hirr := cyclotomic.irreducible (n := 2) (by decide)
  have hsquare : Irreducible ((cyclotomic 2 ℤ).comp (X ^ 2)) := by
    rw [← expand_eq_comp_X_pow, cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2)]
    exact cyclotomic.irreducible (by decide)
  have hdeg : 0 < (cyclotomic 2 ℤ).natDegree := by simp [cyclotomic_two]
  by_contra hfour
  exact (not_irreducible_comp_four_iff _ zeroOne_cyclotomic_two hirr
    (by simp [cyclotomic_two]) hdeg).mp hfour hsquare

-- For X² + 1 the first positive index of a nonzero coefficient is even.
example : Irreducible ((cyclotomic 4 ℤ).comp (X ^ 4)) := by
  have hc4 : cyclotomic 4 ℤ = X ^ 2 + 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide,
      ← cyclotomic_expand_eq_cyclotomic Nat.prime_two (dvd_refl 2), cyclotomic_two,
      map_add, expand_X, map_one]
  have h01 : IsZeroOnePoly (cyclotomic 4 ℤ) := by
    intro i
    rcases i with _ | _ | _ | i <;> simp [hc4, coeff_X_pow, coeff_one]
  have hsquare : Irreducible ((cyclotomic 4 ℤ).comp (X ^ 2)) := by
    rw [← expand_eq_comp_X_pow, cyclotomic_expand_eq_cyclotomic Nat.prime_two (by decide : 2 ∣ 4)]
    exact cyclotomic.irreducible (by decide)
  have hdeg : 0 < (cyclotomic 4 ℤ).natDegree := by
    rw [natDegree_cyclotomic]
    decide
  by_contra hfour
  exact (not_irreducible_comp_four_iff _ h01 (cyclotomic.irreducible (by decide))
    (by simp [hc4, coeff_X_pow]) hdeg).mp hfour hsquare

-- For Φ₃, the square factors as Φ₆ * Φ₃ with both factors nonunits.
example : ¬ Irreducible ((cyclotomic 3 ℤ).comp (X ^ 4)) := by
  have hirr := cyclotomic.irreducible (n := 3) (by decide)
  have hdeg : 0 < (cyclotomic 3 ℤ).natDegree := by
    rw [natDegree_cyclotomic]
    decide
  apply (not_irreducible_comp_four_iff _ zeroOne_cyclotomic_three hirr
    (by simp [cyclotomic_three, coeff_X_pow]) hdeg).mpr
  intro hsquare
  have hfactor : (cyclotomic 3 ℤ).comp (X ^ 2) = cyclotomic 6 ℤ * cyclotomic 3 ℤ := by
    simpa only [expand_eq_comp_X_pow] using
      cyclotomic_expand_eq_cyclotomic_mul Nat.prime_two (n := 3) (by decide) ℤ
  exact (hsquare.isUnit_or_isUnit hfactor).elim
    (cyclotomic.irreducible (n := 6) (by decide)).not_isUnit hirr.not_isUnit

end MathlibExtTest.ZeroOneFourthComposition
