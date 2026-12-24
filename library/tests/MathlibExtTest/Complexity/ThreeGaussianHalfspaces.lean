/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeGaussianHalfspaces
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open MeasureTheory ProbabilityTheory Real

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u v w : E) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (uv : inner ℝ u v = 0) (uw : inner ℝ u w = 0) (vw : inner ℝ v w = 0) :
    (stdGaussian E).real {x | 0 < inner ℝ u x ∧ 0 < inner ℝ v x ∧ 0 < inner ℝ w x} = 1/8 := by
  simpa [uv,uw,vw] using three_gaussian_halfspaces u v w hu hv hw
