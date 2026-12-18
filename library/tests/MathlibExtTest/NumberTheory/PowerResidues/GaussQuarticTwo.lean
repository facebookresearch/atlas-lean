/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.GaussQuarticTwo

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

example : ∃ x : ZMod 73, x ^ 4 = 2 :=
  (ZMod.exists_pow_four_eq_two_iff (by decide)).mpr ⟨3, 1, by decide⟩

example : ¬∃ a b : ℕ, 17 = a ^ 2 + 64 * b ^ 2 := fun h ↦
  (by decide : ¬∃ x : ZMod 17, x ^ 4 = 2) ((ZMod.exists_pow_four_eq_two_iff (by decide)).mpr h)
