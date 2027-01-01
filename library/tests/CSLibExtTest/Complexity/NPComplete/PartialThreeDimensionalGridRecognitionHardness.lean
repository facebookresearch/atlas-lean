/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognitionHardness

/-! # Tests of the rail and clause construction -/

namespace MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition

example : Cslib.Complexity.PolyManyOneRed
    Cslib.CookLevin.satDec partialThreeDimensionalGridRecognitionDec :=
  satDec_polyManyOneRed_partialThreeDimensionalGridRecognition

-- A sparse variable number still uses the first pair of tracks, even when repeated.
example : present [[(1024, true), (1024, true), (1024, true)]] 0 1 = true := by decide
example : present [[(1024, true), (1024, true), (1024, true)]] 0 0 = false := by decide

-- At a chosen positive literal the blocker drops beside the rail, not on it.
example : place (fun _ => 1) (fun _ => 1) (0, 1, 9) = pt 4 5 2 := by decide
example : place (fun _ => 1) (fun _ => 1) (4, 0, 7) = pt 4 3 2 := by decide

-- Neither a mixed clause nor an out-of-range literal is accepted as a source instance.
example : reduce (2, [[(0, true), (1, false), (1, false)]]) = reject := by decide
example : reduce (1, [[(1, false), (1, false), (1, false)]]) = reject := by decide

end MetaMathlibExt.Complexity.NPComplete.PartialThreeDimensionalGridRecognition
