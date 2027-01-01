/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CircleGraphFixedKColoring.Hardness

/-! # Tests for the fixed-palette circle graph reduction -/

namespace CSLibExtTest.Complexity.NPComplete.CircleGraphFixedKColoring.Hardness

open MetaMathlibExt.Complexity.NPComplete.CircleGraphFixedKColoring

-- The public reduction applies at the threshold and with extra colors.
example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (circleGraphFixedKColoringDec 4) :=
  satDec_polyManyOneRed_circleGraphFixedKColoring 4 le_rfl

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec
    (circleGraphFixedKColoringDec 7) :=
  satDec_polyManyOneRed_circleGraphFixedKColoring 7 (by decide)

-- A swap changes the order of the first two bits but not the suffix.
example : Circuit.run Circuit.swap [false, true, true] = some [true, false, true] :=
  Circuit.run_swap _ _ _

-- A comparison reads the far bit, skips a set bit and restores the tracks on success.
example : Circuit.run (Circuit.gap 1) [true, true, false] = some [true, true, false] :=
  Circuit.run_gap true false [true] []

example : Circuit.run (Circuit.gap 1) [true, false, true] = none :=
  Circuit.run_gap true true [false] []

-- The empty board just closes its guards. An unmatched track yields the obstruction.
example : Diagram.draw [] = [(0, 2), (1, 3)] := by decide
example : Diagram.draw [[.start]] = Diagram.conflict := by decide

-- No taps are needed for four colors. One extra color gives one tap per position.
example : (Pad.pad 4 2 [(0, 1)]).length = 17 := by rw [Pad.length_pad]; rfl
example : (Pad.pad 5 2 [(0, 1)]).length = 23 := by rw [Pad.length_pad]; rfl

end CSLibExtTest.Complexity.NPComplete.CircleGraphFixedKColoring.Hardness
