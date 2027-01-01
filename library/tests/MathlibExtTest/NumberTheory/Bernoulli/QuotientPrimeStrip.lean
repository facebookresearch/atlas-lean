/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Bernoulli.QuotientPrimeStrip

open MetaMathlibExt

example : KellnerLargePartAsymptoticConjecture ∧
    (bernoulliIntegralDerivativeIndices 1).Finite :=
  kellnerLargePartAsymptoticConjecture_and_finite_integral_derivative

example : (bernoulliIntegralDerivativeIndices 1).Finite :=
  kellnerLargePartAsymptoticConjecture_and_finite_integral_derivative.2
