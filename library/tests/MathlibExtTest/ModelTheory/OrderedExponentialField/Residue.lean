/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.OrderedExponentialField.Residue

namespace OrderedExponentialField.Tests

open ArchimedeanClass

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The value group is a linearly ordered abelian group. -/
example : IsOrderedAddMonoid (NaturalValueGroup K) := inferInstance

/-- The class of a product is the sum of the classes. -/
example (x y : Kˣ) : unitValue (.ofMul (x * y)) = unitValue (.ofMul x) + unitValue (.ofMul y) :=
  map_add unitValue (.ofMul x) (.ofMul y)

/-- The order of the value group is the order of the values. -/
example (x y : Kˣ) : unitValue (.ofMul y) < unitValue (.ofMul x) ↔
    ∀ m : ℕ, 0 < m → m * |(x : K)| < |(y : K)| :=
  naturalValuation_lt_iff (x : K) y

/-- Mathlib's type of finite elements is the valuation ring. -/
example : FiniteElement K = naturalValuationRing K := rfl

/-- The real exponential is compatible with the natural valuation, and its residue exponential is
the real exponential. -/
example (x : ℝ) : residueIso ℝ (Real.exp x) =
    realExponential.isVCompatible_of_archimedean.residue.exp (residueIso ℝ x) :=
  residueIso_exp realExponential x

end OrderedExponentialField.Tests
