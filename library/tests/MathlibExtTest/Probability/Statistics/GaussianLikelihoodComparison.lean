/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.GaussianLikelihoodComparison

/-! # Checks of Gaussian likelihood comparison -/

@[expose] public section

open ProbabilityTheory Real

-- A tie at equal variances and equidistant means is not a strict preference.
example : ¬ gaussianPDFReal (-1) 1 0 < gaussianPDFReal 1 1 0 := by
  rw [gaussianPDFReal_lt_iff_standardized_sq 1 (-1) 0 (by norm_num) (by norm_num)]
  norm_num

-- At a shared mean the narrower density wins solely through its normalization.
example : gaussianPDFReal 3 4 3 < gaussianPDFReal 3 1 3 := by
  rw [gaussianPDFReal_lt_iff_standardized_sq 3 3 3 (by norm_num) (by norm_num)]
  simpa using log_pos (by norm_num : (1 : ℝ) < 4)
