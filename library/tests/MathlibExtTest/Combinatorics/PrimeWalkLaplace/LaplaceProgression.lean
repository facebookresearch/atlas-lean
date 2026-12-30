/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceProgression

/-!
# Removing prime powers and the modulus one limit
-/

open MathlibExt.Combinatorics.PrimeWalk Filter
open scoped Topology

example (X : ℝ) : primeMass (1 : ZMod 3) X 4 = 0 := by
  simp [primeMass, show ¬ Nat.Prime 4 by decide]

example : Tendsto (classMass (1 : ZMod 1)) atTop (𝓝 (1 / 201)) := by
  simpa [classLimit] using tendsto_classMass (isUnit_one : IsUnit (1 : ZMod 1))
