/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.LaplaceRoots

/-!
# Orders one and two
-/

open MathlibExt.Combinatorics.PrimeWalk

example : ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ 2 = 1 ∧ ‖(-1 : ℂ) - w‖ ≤ 0 := by
  simpa using nearby_root (-1) (by decide : 0 < 2)

example : ∃ a : ZMod 1, IsUnit a ∧ ZMod.stdAddChar a = 1 :=
  unit_frequency orderOf_one
