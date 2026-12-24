/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianInformationVariance

open InformationTheory Real MeasureTheory ProbabilityTheory

-- Correlation minus one half still contributes positive variance, one quarter nat squared.
example := by
  have h := (gaussian_rescaled_log_ratio_moments (-(1 / 2)) (by norm_num) (by norm_num)).2
  norm_num at h
  exact h
