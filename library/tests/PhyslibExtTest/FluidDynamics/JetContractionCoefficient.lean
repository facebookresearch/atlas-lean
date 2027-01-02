/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.JetContractionCoefficient

/-! # Tests for the coefficient of contraction of a liquid jet -/

open FluidDynamics

variable {S S' : ℝ}

example (hS : 0 < S) (hS' : 0 < S') : 0 < jetContractionCoefficient S S' hS hS' :=
  div_pos hS' hS

example (hS : 0 < S) : jetContractionCoefficient S S hS hS = 1 :=
  div_self hS.ne'

example (hS : 0 < S) (hS' : 0 < S') : jetContractionCoefficient S S' hS hS' * S = S' :=
  div_mul_cancel₀ S' hS.ne'
