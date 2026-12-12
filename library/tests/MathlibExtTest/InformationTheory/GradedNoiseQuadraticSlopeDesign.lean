/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GradedNoiseQuadraticSlopeDesign
import Mathlib.Tactic

open InformationTheory Real Set

-- Endpoint noise scales one and two, interior scale 3-x. N times variance 225
-- is achieved only at x=1/2 with budget fractions 1/5, 2/3 and 2/15.
example (x p q r : ℝ) (xi : x∈Ioo (0:ℝ) 1) (pp : 0<p) (qp : 0<q) (rp : 0<r)
    (mass : p+q+r=1) (risk : ((1+x)/x)^2/p+(((1-x)*3+x*2)/(x*(1-x)))^2/q+
      (2*x/(1-x))^2/r=225) : x=1/2 ∧ p=1/5 ∧ q=2/3 ∧ r=2/15 := by
  have h := ((graded_noise_quadratic_slope_design 1 2 3 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).2.2.2.2.2.2 x xi p q r pp qp rp mass).2
  norm_num at h; exact h.mp (by simpa using risk)
