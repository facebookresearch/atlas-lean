/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CommonFoldQuadraticGapSwap
import Mathlib.Tactic

/-! # Root gaps confused with an unreported fold stride

Symmetric outer products and their hidden common stride are introduced here. -/

namespace CommonFoldQuadraticGapSwapTest
open MathlibExt.InformationTheory.CommonFoldQuadraticGapSwap

example : outer 2 1 9 2 4 = outer 2 1 4 3 4 ∧ outer 2 1 9 2 4 ≠ outer 2 1 9 3 4 := by
  norm_num [outer]

end CommonFoldQuadraticGapSwapTest
