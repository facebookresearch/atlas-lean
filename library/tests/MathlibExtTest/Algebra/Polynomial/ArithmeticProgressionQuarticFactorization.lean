/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.ArithmeticProgressionQuarticFactorization

/-!
# The quartic with coefficients one through five

The equality case `d = a = 1` is covered by the factorization obstruction.
-/

open Polynomial

example : ¬ ∃ g h : ℤ[X], g.natDegree = 2 ∧ h.natDegree = 2 ∧
    ∑ i ∈ Finset.range 5, C ((1 : ℤ) + i) * X ^ (4 - i) = g * h := by
  simpa using MetaMathlibExt.arithProgPoly_four_not_mul_quadratics
    (a := 1) (d := 1) (by decide) (by decide) (by decide)
