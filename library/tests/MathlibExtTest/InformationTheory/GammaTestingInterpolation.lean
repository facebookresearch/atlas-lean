/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.GammaTestingInterpolation

open ProbabilityTheory MeasureTheory Real

-- Between the unit exponential and shape three at unit rate the midpoint has shape two.
example := by
  have half := (InformationTheory.gamma_testing_interpolation 1 3 1 1 (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num)).2.2
  norm_num at half
  exact half
