/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameDistinct

/-!
# Tests for distinctness and equality of self-delimiting frames

Tests covered in this file:
- `distinctFrames` on the empty bit string, two distinct frames, two repeated frames, and an
  incomplete frame `[true]`.
- `sameFrame` on equal empty payloads, equal nonempty payloads, and distinct payloads.
- Public polynomial-time statements `polyDistinctFrames` and `polySameFrame`.
-/

namespace CSLibExtTest.Computability.Complexity.PolynomialEncoding.FrameDistinct

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop

example : distinctFrames [] = true := by decide

example : distinctFrames (delimit [false] ++ delimit [true]) = true := by decide

example : distinctFrames (delimit [false] ++ delimit [false]) = false := by decide

example : distinctFrames [true] = false := by decide

example : sameFrame [] [] = true := by decide

example : sameFrame [true, false] [true, false] = true := by decide

example : sameFrame [false] [false, true] = false := by decide

example : IsPolyTime fun s => distinctFrames (firstFrame s) :=
  polyDistinctFrames polyFirstFrame

example : IsPolyTime fun s => sameFrame (firstFrame s) (afterFrame s) :=
  polySameFrame

end CSLibExtTest.Computability.Complexity.PolynomialEncoding.FrameDistinct
