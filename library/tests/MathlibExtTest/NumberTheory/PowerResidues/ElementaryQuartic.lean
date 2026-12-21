/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerResidues.ElementaryQuartic

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

example : ∃ x : ZMod 17, x^4 = -1 :=
  (ZMod.fourth_power_neg_one_neg_four (p := 17) (by decide)).1.mpr rfl
