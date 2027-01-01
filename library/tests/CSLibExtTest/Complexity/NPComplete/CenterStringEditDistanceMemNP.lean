/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CenterStringEditDistanceMemNP

/-! # Tests for the CENTER STRING distance-table verifier -/

namespace MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance

open BitstringEncoding

example : centerStringEditDistanceDec ∈ Cslib.Complexity.NP := centerStringEditDistance_mem_NP

-- A substitution costs one. Both boundary cells and the empty diagonal are needed.
private def boundary : List Cell :=
  [([], [1], 1, [false]), ([0], [], 1, [true]), ([], [], 0, [])]

private def substitution : Certificate := ([0], ([0], [1], 1, [false]) :: boundary)

example : check (2, [[1]], 1) substitution = true := by decide

example : check (2, [[1]], 0) substitution = false := by decide

-- A forged zero, an overestimate, and an incomplete table fail even with a generous radius.
example : check (2, [[1]], 4) ([0], ([0], [1], 0, []) :: boundary) = false := by decide

example : check (2, [[1]], 4) ([0], ([0], [1], 2, [true, true]) :: boundary) = false := by decide

example : check (2, [[1]], 4) ([0], [([0], [1], 1, [false])]) = false := by decide

-- The empty centre only needs the base case, regardless of how large the radius is.
example : check (2, [[1]], 1024) ([], [([], [1], 1, [true])]) = true := by decide

-- Word comparison uses numerical values: [false] and [false, true] both decode to two.
example : bitDecode (α := Word) (delimit [false]) = some [2] ∧
    bitDecode (α := Word) (delimit [false, true]) = some [2] := by decide

-- The zero-cost diagonal is available for equal symbols.
example : check (1, [[0]], 0) ([0], [([0], [0], 0, []), ([], [0], 1, [false]),
    ([0], [], 1, [false]), ([], [], 0, [])]) = true := by decide

example : centerStringEditDistanceDec [true] = false := by rfl

example : bitDecode (α := Certificate) [true] = none := by decide

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
