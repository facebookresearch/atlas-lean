/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BalancingRepdigitBalancingNumRepdigitDiff

/-!
# Tests for balancing numbers that are differences of repdigits

Both values occur, and the initial terms show why the lower bound on the index matters.
-/

namespace MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumRepdigitDiff

open MetaMathlibExt

example : balancingNum 2 = 6 ∨ balancingNum 2 = 35 :=
  balancingNum_repdigitDiff 2 le_rfl isRepdigitDiff_six

example : balancingNum 3 = 6 ∨ balancingNum 3 = 35 :=
  balancingNum_repdigitDiff 3 (by decide)
    ⟨44, 9, ⟨4, 2, by decide⟩, isRepdigit_of_le 9 (by decide) le_rfl, rfl⟩

example : ¬ IsRepdigitDiff 204 := by
  intro h
  exact absurd (balancingNum_repdigitDiff 4 (by decide) h) (by decide)

example : IsRepdigitDiff (balancingNum 0).toNat :=
  ⟨1, 1, isRepdigit_of_le 1 le_rfl (by decide), isRepdigit_of_le 1 le_rfl (by decide), rfl⟩

example : IsRepdigitDiff (balancingNum 1).toNat :=
  ⟨2, 1, isRepdigit_of_le 2 (by decide) (by decide), isRepdigit_of_le 1 le_rfl (by decide), rfl⟩

end MathlibExtTest.NumberTheory.BalancingRepdigitBalancingNumRepdigitDiff
