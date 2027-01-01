/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThreeHardness
import Mathlib.Tactic.NormNum

/-! # Tests for the reduction to unit MIN-SUM MULTICENTER -/

namespace MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec minSumMulticenterUnitPlanarMaxDegreeThreeDec :=
  satDec_polyManyOneRed_minSumMulticenterUnitPlanarMaxDegreeThree

-- A dangling bit gives the empty dense formula, hence just one four-vertex path.
example : output [true] =
    (4, [(0, 1, 1), (1, 2, 1), (2, 3, 1)], [1, 1, 1, 1], 2, 2, 1) := rfl

-- A single empty clause gives one variable block and two tiles, not the empty formula.
example : (output [false, false]).1 = 860 ∧ (output [false, false]).2.2.2 = (287, 573, 1) :=
  ⟨rfl, rfl⟩

-- Original edge order need not agree with the increasing coordinate sum.
example : wire 1 (0, 1) = (0, 7) ∧ wire 1 (1, 4) = (7, 16) := by decide

example (a b : Fin 2) : snap (a, b, 0) = a ∧ snap (a, b, 1 / 2) = a ∧ snap (a, b, 1) = b := by
  norm_num [snap]

end MetaMathlibExt.Complexity.NPComplete.MinSumMulticenterUnitPlanarMaxDegreeThree
