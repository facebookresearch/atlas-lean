/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianBumpNoiseResponse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

example (u b r : ℝ) (hu : 0 < u) (hr : |r| ≤ 1) (ne : r ≠ 0) :
    (∫ z, exp (-u*(r*(b/r)+sqrt (1-r^2)*z-b)^2) ∂gaussianReal 0 1)=
      1/sqrt (1+2*u*(1-r^2)) :=
  ((gaussian_bump_noise_response u b r hu hr).2.1 ne (b/r)).2.mpr rfl
