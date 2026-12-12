/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.Ring
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.Algebra.IntertwinedIntegerSequencesKasselReutenauerPolyNormMultiplicativeRootOfUnity

/-!
# Tests for multiplicativity at roots of unity of order at most 4

Each order is exercised on positive coprime inputs greater than one.

Source: C. Kassel and C. Reutenauer, *Pairs of Intertwined Integer Sequences*,
Journal of Integer Sequences 29 (2026), Article 26.4.4, Proposition 2.2
(arXiv:2507.15780).
-/

open Polynomial MetaMathlibExt

namespace MathlibExtTest.Algebra

namespace IntertwinedIntegerSequencesKasselReutenauerPolyNormMultiplicativeRootOfUnity

example :
    ‖aeval (2 : ℂ) (kasselReutenauerPoly (2 * 3))‖ =
      ‖aeval (2 : ℂ) (kasselReutenauerPoly 2)‖ *
        ‖aeval (2 : ℂ) (kasselReutenauerPoly 3)‖ := by
  simpa only [inv_one, one_add_one_eq_two] using
    kasselReutenauerPoly_norm_multiplicative_rootOfUnity (1 : ℂ) 1
      (Or.inl rfl) (IsPrimitiveRoot.one_right_iff.mpr rfl)
      2 3 (by decide) (by decide) (by decide)

example :
    ‖aeval (-2 : ℂ) (kasselReutenauerPoly (5 * 13))‖ =
      ‖aeval (-2 : ℂ) (kasselReutenauerPoly 5)‖ *
        ‖aeval (-2 : ℂ) (kasselReutenauerPoly 13)‖ := by
  simpa only [inv_neg, inv_one, show (-1 : ℂ) + -1 = -2 by ring] using
    kasselReutenauerPoly_norm_multiplicative_rootOfUnity (-1 : ℂ) 2
      (Or.inr (Or.inl rfl)) (IsPrimitiveRoot.neg_one 0 (by decide))
      5 13 (by decide) (by decide) (by decide)

example :
    let q := Complex.exp (2 * Real.pi * Complex.I / 3)
    ‖aeval (q + q⁻¹) (kasselReutenauerPoly (3 * 7))‖ =
      ‖aeval (q + q⁻¹) (kasselReutenauerPoly 3)‖ *
        ‖aeval (q + q⁻¹) (kasselReutenauerPoly 7)‖ := by
  exact kasselReutenauerPoly_norm_multiplicative_rootOfUnity _ 3
    (Or.inr (Or.inr (Or.inl rfl))) (Complex.isPrimitiveRoot_exp 3 (by decide))
    3 7 (by decide) (by decide) (by decide)

example :
    ‖aeval (0 : ℂ) (kasselReutenauerPoly (3 * 11))‖ =
      ‖aeval (0 : ℂ) (kasselReutenauerPoly 3)‖ *
        ‖aeval (0 : ℂ) (kasselReutenauerPoly 11)‖ := by
  simpa only [Complex.inv_I, add_neg_cancel] using
    kasselReutenauerPoly_norm_multiplicative_rootOfUnity Complex.I 4
      (Or.inr (Or.inr (Or.inr rfl))) Complex.isPrimitiveRoot_I
      3 11 (by decide) (by decide) (by decide)

end IntertwinedIntegerSequencesKasselReutenauerPolyNormMultiplicativeRootOfUnity

end MathlibExtTest.Algebra
