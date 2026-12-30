/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.Ring
import MathlibExt.Algebra.MvPolynomial.MixedRayleigh

open MvPolynomial MixedRayleigh

-- The second derivative contributes on the diagonal for a quadratic polynomial.
example : difference (X 0 ^ 2 : MvPolynomial (Fin 1) ℤ) 0 0 = 2 * X 0 ^ 2 := by
  simp only [difference, pow_two, pderiv_mul, pderiv_X_self, one_mul, mul_one, map_add]
  ring

-- The mixed difference of xy + 1 is -1, also after extending coefficients and swapping indices.
example : let g : MvPolynomial (Fin 2) ℝ := X 0 * X 1 + 1
    difference g 0 1 = -1 ∧ difference (MvPolynomial.map (algebraMap ℝ ℂ) g) 1 0 = -1 := by
  intro g
  have h : difference g 0 1 = -1 := by
    simp only [g, difference, map_add, pderiv_mul, pderiv_X_self, pderiv_one,
      pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1), pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add]
    ring
  obtain ⟨_, _, _, _, hsymm, _, hmap⟩ :=
    rules (by decide) 0 1 (MvPolynomial.map (algebraMap ℝ ℂ) g) g
  exact ⟨h, by rw [← hsymm, ← hmap, h, map_neg, map_one]⟩
