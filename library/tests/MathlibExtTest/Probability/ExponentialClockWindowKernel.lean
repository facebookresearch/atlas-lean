/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.Probability.ExponentialClockWindowKernel
import Mathlib.Tactic.Linter.Lint

/-! # Checks for the exponential-clock window kernel -/

open ProbabilityTheory.ExponentialClock

-- The first arrival is included: it occurs at the right endpoint, before the next arrival.
example : prefixWeight (fun _ ↦ 2) 1 0 1 (fun _ ↦ 1) = 2 := by
  norm_num [prefixWeight, Fin.tail]

-- The same gap has zero weight when the factor at the arrival is negative.
example : prefixWeight (fun _ ↦ -2) 1 0 1 (fun _ ↦ 1) = 0 := by
  norm_num [prefixWeight, Fin.tail]

#print axioms lintegral_prefixWeight
#lint only unusedArguments in MathlibExt.Probability.ExponentialClockWindowKernel
