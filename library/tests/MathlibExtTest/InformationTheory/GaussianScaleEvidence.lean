/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.GaussianScaleEvidence

open InformationTheory Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal

-- For the samples zero and two the centered sum is two, and the evidence optimum is two.
example := by
  let x : Fin 2 → ℝ := ![0, 2]
  have h := gaussian_scale_evidence 2 (by decide) x
  norm_num [x, Fin.sum_univ_succ] at h
  exact h
