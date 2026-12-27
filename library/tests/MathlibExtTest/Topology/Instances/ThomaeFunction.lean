/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Instances.ThomaeFunction
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.GCD

example : Real.dirichletFunction 0 = 1 ∧ Real.dirichletFunction (√2) = 0 := by
  simp [Real.dirichletFunction, irrational_sqrt_two]

example : ¬ Continuous Real.dirichletFunction :=
  fun h => Real.not_continuousAt_dirichletFunction 0 h.continuousAt

-- The rational value uses the reduced denominator, not the displayed fraction's denominator.
example : Real.thomaeFunction (((2 / 4 : ℚ) : ℝ)) = 1 / 2 := by
  have hd : (2 / 4 : ℚ).den = 2 := by norm_num
  rw [Real.thomaeFunction, Rat.cast_injective.extend_apply, hd]
  norm_num

example : ContinuousAt Real.thomaeFunction (√2) :=
  (Real.continuousAt_thomaeFunction_iff_irrational _).mpr irrational_sqrt_two

-- Zero is an endpoint of the book's interval but is covered by the whole-line result.
example : ¬ ContinuousAt Real.thomaeFunction 0 := by
  intro h
  simpa using (Real.continuousAt_thomaeFunction_iff_irrational 0).mp h
