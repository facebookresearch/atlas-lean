/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.GaussianStressCorrelator
import Mathlib.Tactic.NormNum

open ConformalFieldTheory.Gaussian

-- The central coefficient is one half at unit separation.
example : splitStressCorrelator 1 0 (0, 0) = (1 / 2 : ℂ) := by
  rw [splitStressCorrelator_zero]
  norm_num

-- Weight two gives the fourth power under a change of separation.
example : splitStressCorrelator 2 0 (0, 0) = (1 / 32 : ℂ) := by
  rw [splitStressCorrelator_zero]
  norm_num

-- Both splittings remain nonzero; the two cross contractions have unequal denominators.
example : splitStressCorrelator 0 1 (1 / 2, 1 / 4) = (244 / 225 : ℂ) := by
  rw [splitStressCorrelator, vacuum_stress_mul_stress]
  norm_num [currentContraction]

-- The totalized diagonal value does not assert continuity at coincident centres.
example : splitStressCorrelator 0 0 (0, 0) = 0 := by
  rw [splitStressCorrelator_zero]
  norm_num

example : splitStressCorrelator 0 0 (1 / 10, 1 / 10) = (2500 : ℂ) := by
  rw [splitStressCorrelator, vacuum_stress_mul_stress]
  norm_num [currentContraction]

#print axioms ConformalFieldTheory.Gaussian.splitStressCorrelator_zero
#print axioms ConformalFieldTheory.Gaussian.continuousAt_splitStressCorrelator
#print axioms ConformalFieldTheory.Gaussian.moment_four
#print axioms ConformalFieldTheory.Gaussian.vacuum_stress
#print axioms ConformalFieldTheory.Gaussian.vacuum_stress_mul_stress
#print axioms ConformalFieldTheory.Gaussian.freeBosonStressCorrelator_limit
