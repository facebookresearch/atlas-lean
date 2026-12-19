/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapConstantUpperBoundHauglandUnpublished1993Holds

import Mathlib.Tactic.NormNum

/-!
# Tests for Haugland's unpublished 1993 upper bound

We derive the strict corollary $C_{1b} < 0.386$ from the proved $0.385694$ bound.

Source: Jan Kristian Haugland, unpublished (1993), as recorded in
*Optimization Constants in Mathematics* (crowdsourced repository curated by Terence Tao),
Constant 1b, https://teorth.github.io/optimizationproblems/constants/1b.html.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory
namespace ErdosMinimumOverlapConstantUpperBoundHauglandUnpublished1993Holds

open MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

example : C₁ᵦ < (386 : ℝ) / 1000 := by
  exact lt_of_le_of_lt upperBound_Haugland_unpublished_1993_holds (by norm_num)

end ErdosMinimumOverlapConstantUpperBoundHauglandUnpublished1993Holds
end MathlibExtTest.NumberTheory
