/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianTubeContactJump
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

open Metric Set MeasureTheory ProbabilityTheory

example (d : ℝ) (hd : 0 < d) :
    let M := fun r => (gaussianReal 0 1).real (ball (-d) r ∪ ball d r)
    let φ := gaussianPDFReal 0 1
    HasDerivWithinAt M (φ (d+d) + φ (-d-d) + 2 * φ 0) (Icc 0 d) d := by
  simpa only [zero_add,zero_sub] using (gaussian_tube_contact_jump 0 d hd).2.2.1
