/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.MinusSixPrimeSplitting

open NumberField Module

example {K : Type*} [Field K] [NumberField K] (hK : finrank ℚ K = 2) {θ : K} (hθ : θ ^ 2 = -6) :
    (Ideal.span {(17 : 𝓞 K)}).IsPrime :=
  ((minus_six_prime_splitting hK hθ (p := 17) (by decide) (by decide) (by decide)).2
    (by decide)).1

#print axioms minus_six_prime_splitting
