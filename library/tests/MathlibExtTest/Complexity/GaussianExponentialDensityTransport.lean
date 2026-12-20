/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianExponentialDensityTransport
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Real MeasureTheory ProbabilityTheory

example (a b : ℝ) (ne : a ≠ b) :
    (∫ z : ℝ, (exp (a*z-a^2/2) - exp (b*z-b^2/2))^2 ∂gaussianReal 0 1) ≠ 0 :=
  fun zero => ne ((gaussian_exponential_density_transport a b).2.2.2.mp zero)
