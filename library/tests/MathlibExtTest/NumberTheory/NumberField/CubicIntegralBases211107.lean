/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.CubicIntegralBases211107

open NumberField
open scoped IntermediateField

example {K : Type*} [Field K] [NumberField K] (θ : K) (hg : ℚ⟮θ⟯ = ⊤)
    (h : θ ^ 3 - θ - 4 = 0) : discr K = -107 := (cubic_minus_107_integral_basis θ hg h).2.2.1

#print axioms cubic_minus_211_integral_basis
#print axioms cubic_minus_107_integral_basis
