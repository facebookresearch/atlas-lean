/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.EndpointOnlyPoissonExposure
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- In a window of length two at unit rate, retaining only the endpoints
-- discards effective exposure of exactly four times exp(-2) on average.
example : (∫ x in (0:ℝ)..2,(1-exp (-x))*(1-exp (x-2)))=4*exp (-2) := by
  have h := (endpoint_only_poisson_exposure 1 2 (by norm_num) (by norm_num)).2.1
  norm_num at h; linarith only [h]
