/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.EarthScience.ViscousDiskSpreading
import Mathlib.Tactic.NormNum

/-!
# Checks for the self-similar disk profile
-/

open WantedExt.EarthScience.ProtoplanetaryDiskStabilityMigrationWanted

-- A decreasing viscosity is allowed. At the reference radius and initial time the
-- normalised density is exp(-1), regardless of the viscosity exponent.
example : lbpViscosity 1 1 (-1) 2 = 1 / 2 := by
  norm_num [lbpViscosity, Real.rpow_neg_one]

example (γ : ℝ) : lbpSigma (3 * Real.pi) 1 1 γ 1 0 = Real.exp (-1) := by
  simp [lbpSigma, Real.pi_ne_zero]

-- For γ = 1 and viscous time 1, the transition radius moves from 1 to 2.
-- A fixed radius of 3/2 therefore sees outward flow first and inward flow later.
example : 0 < lbpRadialVelocity 1 (4 / 3) 2 1 (3 / 2) 0 ∧
    lbpRadialVelocity 1 (4 / 3) 2 1 (3 / 2) 1 < 0 := by
  have h := (lynden_bell_pringle_viscous_disk_spreading 1 1 (4 / 3) 2 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2.1
  refine ⟨(h 0 le_rfl (3 / 2) (by norm_num)).2 ?_,
    (h 1 zero_le_one (3 / 2) (by norm_num)).1 ?_⟩ <;>
    norm_num [lbpTransitionRadius, lbpViscousTime, Real.rpow_one]
