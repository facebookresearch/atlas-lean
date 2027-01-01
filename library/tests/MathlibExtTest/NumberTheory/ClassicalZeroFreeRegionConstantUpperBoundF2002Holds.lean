/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds

/-! # Tests for `MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds` -/

namespace MathlibExtTest.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds

open MathlibExt.NumberTheory.ClassicalZeroFreeRegionConstantWanted

-- The upper bound implies weaker ones, such as `9`.
example : classicalZeroFreeRegionConstant ≤ 9 :=
  le_trans upperBound_F2002_holds (by norm_num)

-- It implies the bound `34.82` of `upperBound_dlVP1899`.
example : upperBound_dlVP1899 :=
  le_trans upperBound_F2002_holds (by norm_num)

end MathlibExtTest.ClassicalZeroFreeRegionConstantUpperBoundF2002Holds
