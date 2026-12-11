/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianQuantileRiskMinimum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Set

example (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) (t : ℝ)
    (ne : t ≠ cdfQuantile (gaussianReal 0 1) p) :
    gaussianPDFReal 0 1 (cdfQuantile (gaussianReal 0 1) p) <
      ∫ x, p*max (x-t) 0+(1-p)*max (t-x) 0 ∂gaussianReal 0 1 := by
  have h := (gaussian_quantile_risk_minimum p hp).2.2.2 t
  exact lt_of_le_of_ne h.1 (fun e => ne (h.2.mp e.symm))
