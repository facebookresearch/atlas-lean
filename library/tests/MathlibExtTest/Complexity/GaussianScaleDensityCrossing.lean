/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianScaleDensityCrossing
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory Real

example (a b : NNReal) (ha : 0 < a) (hab : a < b) :
    gaussianPDFReal 0 (b^2) 0 < gaussianPDFReal 0 (a^2) 0 := by
  have H := gaussian_scale_density_crossing a b ha hab
  exact (H.2.1 0).mpr (by simpa only [abs_zero] using H.1)
