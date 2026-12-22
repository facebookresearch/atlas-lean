/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.CubicFibers

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

example : Nat.card {x : ZMod 7 // x^3 = 6} = 3 := by
  rw [ZMod.card_cubic_fiber_split (by decide)]; decide

example : (7 : ZMod 11)^3 = 2 := (ZMod.cube_eq_iff_eq_inverse_power (by decide) ..).mpr (by decide)
