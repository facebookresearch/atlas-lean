/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.BoundedDiameterAugmentationMemNP

/-! # Tests for the bounded-diameter augmentation verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation

open MetaMathlibExt.BitstringEncoding (bitEncode)

example : boundedDiameterAugmentationDec ∈ Cslib.Complexity.NP :=
  boundedDiameterAugmentation_mem_NP

-- Two isolated vertices require exactly one edge. Its orientation is immaterial.
private def isolated : BoundedDiameterAugmentationInstance := ([true, true], [], 1, 1)

private def levels : List Level := [(0, 0, 0), (0, 1, 1), (1, 1, 0), (1, 0, 1)]

private def witness : Certificate := (2, [], [(1, 0)], [0, 1], levels)

example : verify (bitEncode isolated, bitEncode witness) = true := by decide

-- The correct records do not justify themselves without the added edge.
example : check isolated (2, [], [], [0, 1], levels) = false := by decide

-- Even repeated edges consume space in the proposed list.
example : check isolated (2, [], [(1, 0), (0, 1)], [0, 1], levels) = false := by decide

-- The vertex enumeration cannot omit a vertex by repeating another one.
example : check isolated (2, [], [(1, 0)], [0, 0], [(0, 0, 0)]) = false := by decide

-- Missing pair, non-decreasing parent and level beyond the diameter bound.
example : check isolated (2, [], [(1, 0)], [0, 1], levels.take 3) = false := by decide

example : check isolated (2, [], [(1, 0)], [0, 1], (0, 0, 1) :: levels) = false := by decide

example : check isolated (2, [], [(1, 0)], [0, 1], (2, 0, 1) :: levels) = false := by decide

-- A truncated certificate or instance fails decoding.
example : verify (bitEncode isolated, [true]) = false := by decide
example : verify ([true], bitEncode witness) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.BoundedDiameterAugmentation
