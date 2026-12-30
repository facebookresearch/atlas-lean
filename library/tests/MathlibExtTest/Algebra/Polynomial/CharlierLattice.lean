/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Polynomial.CharlierLattice
import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric

/-! # Boundary values and the hypergeometric form of the Charlier weights -/

open CharlierLattice MetaMathlibExt.GeneralizedHypergeometric

/-- The integer predecessor of zero and the initial weight are distinct. -/
example (a b : ℝ) : weight a b ((0 : ℤ) - 1) = 0 ∧ weight a b 0 = 1 := by
  simp [weight]

/-- The first positive index gives the relation between the two initial weights. -/
example (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : a = b * weight a b 1 := by
  simpa [weight] using (pearson a b ha hb 1).2.2

/-- The weight at a nonnegative index is the corresponding term of the `₀F₁` series. -/
example (a b : ℝ) (k : ℕ) :
    weight a b k = a ^ k * generalizedHypergeometricCoefficient 0 {b} k := by
  simp [weight, generalizedHypergeometricCoefficient, div_eq_mul_inv, mul_comm]
