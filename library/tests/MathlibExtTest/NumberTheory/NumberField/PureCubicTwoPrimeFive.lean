/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.PureCubicTwoPrimeFive

open NumberField Polynomial Ideal

#print axioms pure_cubic_two_factor_five

example {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (ht : Algebra.adjoin ℤ {θ} = ⊤)
    (hm : minpoly ℤ θ = X ^ 3 - 2) : (span {1 + θ ^ 2}).absNorm = 5 :=
  (pure_cubic_two_factor_five θ ht hm).2.2.2.1
