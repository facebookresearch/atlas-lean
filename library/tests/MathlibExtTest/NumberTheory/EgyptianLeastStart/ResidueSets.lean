/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EgyptianLeastStart.ResidueSets

/-!
# A binary cover modulo seven and a denominator nonzero modulo five
-/

open MathlibExt.NumberTheory.EgyptianLeastStart

example : Covers 7 7 := binary_cover (by decide) (by decide)

example : (24 : ZMod 5) ≠ 0 := by
  exact_mod_cast denominator_ne_zero (p := 5) (d := 24) (by decide) (by decide)
    ⟨3, 3, by decide, by decide, rfl⟩
