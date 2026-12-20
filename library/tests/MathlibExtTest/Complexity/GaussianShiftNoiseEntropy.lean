/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianShiftNoiseEntropy
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

example (a b : ℝ) (ne : a ≠ b) :
    let D := fun m n : ℝ => ∫ x,log (gaussianPDFReal m 1 x/gaussianPDFReal n 1 x) ∂gaussianReal m 1
    D ((-1/2)*a) ((-1/2)*b)/D a b=1/4 := by
  simpa only [show (-1/2:ℝ)^2=1/4 by norm_num] using
    (gaussian_shift_noise_entropy a b (-1/2) (by norm_num)).2.2.2 ne
