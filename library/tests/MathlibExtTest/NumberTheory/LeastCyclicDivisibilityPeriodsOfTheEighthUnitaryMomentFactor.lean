/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastCyclicDivisibilityPeriodsOfTheEighthUnitaryMomentFactor

import Mathlib

open MetaMathlibExt

example : ∃ f : ℕ → Bool, (List.range 1728).countP f = 338 :=
  ⟨_, least_cyclic_divisibility_periods_of_the_eighth_unitary_moment_factor.2.2.2.1⟩
