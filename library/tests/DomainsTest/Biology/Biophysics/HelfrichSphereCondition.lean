/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.HelfrichSphereStability
import Mathlib.Tactic.NormNum

/-! # Tests for the Helfrich sphere condition -/

namespace DomainsTest.Biology.Biophysics.HelfrichSphereCondition

open WantedExt.Biology.Biophysics.HelfrichSphereStabilityWanted

-- Evaluate the shape equation directly at `K = H²` and `∇²H = 0`, without clearing denominators.
example : shapeLHS (-3 / 4) 1 2 (1 / 2) (-1 / 2) (1 / 2 ^ 2) 0 = 0 := by
  rw [show (1 / 2 ^ 2 : ℝ) = (-1 / 2) ^ 2 by norm_num, shapeLHS_at_mean_sq]
  norm_num

-- Evaluate the sphere polynomial separately at the same pressure.
example : (-3 / 4 : ℝ) * 2 ^ 2 + 2 * 1 * 2 - 2 * (1 / 2) * (2 - (1 / 2) * 2) = 0 := by
  norm_num

example : shapeLHS (1 / 4) 1 2 (1 / 2) (-1 / 2) (1 / 2 ^ 2) 0 = 1 := by
  rw [show (1 / 2 ^ 2 : ℝ) = (-1 / 2) ^ 2 by norm_num, shapeLHS_at_mean_sq]
  norm_num

example : (1 / 4 : ℝ) * 2 ^ 2 + 2 * 1 * 2 - 2 * (1 / 2) * (2 - (1 / 2) * 2) = 4 := by
  norm_num

-- A client obtains equilibrium from the polynomial condition alone.
example : shapeLHS (-3 / 4) 1 2 (1 / 2) (-1 / 2) (1 / 2 ^ 2) 0 = 0 := by
  apply (shapeLHS_sphere_eq_zero_iff (-3 / 4) 1 2 (1 / 2) 2 (by norm_num)).2
  norm_num

end DomainsTest.Biology.Biophysics.HelfrichSphereCondition
