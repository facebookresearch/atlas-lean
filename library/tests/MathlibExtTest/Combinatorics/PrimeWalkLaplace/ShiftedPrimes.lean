/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.ShiftedPrimes

/-!
# Both shifts modulo a composite number
-/

open MathlibExt.Combinatorics.PrimeWalk

example : IsUnit (shiftClass 12 0) := unit_shiftClass 12 (.inl rfl)

example : IsUnit (shiftClass 12 2) := unit_shiftClass 12 (.inr rfl)

example (X : ℝ) : response 12 2 X 1 = classMass (shiftClass 12 2) X :=
  response_root (by simp) _ _
