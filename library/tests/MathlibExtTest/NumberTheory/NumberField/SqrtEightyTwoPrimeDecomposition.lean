/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.SqrtEightyTwoPrimeDecomposition

open NumberField Module

example {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) {θ : K}
    (hθ : θ ^ 2 = 82) : (Ideal.span {(5 : 𝓞 K)}).IsPrime :=
  (primeDecomposition_sqrt_eightyTwo hK hθ).2.2.1

#print axioms NumberField.primeDecomposition_sqrt_eightyTwo
