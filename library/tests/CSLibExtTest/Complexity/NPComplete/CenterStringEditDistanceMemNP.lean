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

example : verify (bitEncode (2, [[1]], 1), bitEncode substitution) = true := by decide

example : verify (bitEncode (2, [[1]], 0), bitEncode substitution) = false := by decide

-- A forged zero, an overestimate, and an incomplete table fail even with a generous radius.
example : check (2, [[1]], 4) ([0], ([0], [1], 0, []) :: boundary) = false := by decide

example : check (2, [[1]], 4) ([0], ([0], [1], 2, [true, true]) :: boundary) = false := by decide

example : check (2, [[1]], 4) ([0], [([0], [1], 1, [false])]) = false := by decide

-- The empty centre only needs the base case, regardless of how large the radius is.
example : verify (bitEncode (2, [[1]], 1024), bitEncode (([], [([], [1], 1, [true])]) :
    Certificate)) = true := by decide

-- Word comparison uses numerical values: [false] and [false, true] both decode to two.
example : sameWord (delimit [false]) (delimit [false, true]) = true := by decide

-- The zero-cost diagonal is available for equal symbols.
example : check (1, [[0]], 0) ([0], [([0], [0], 0, []), ([], [0], 1, [false]),
    ([0], [], 1, [false]), ([], [], 0, [])]) = true := by decide

example : verify ([true], bitEncode substitution) = false := by decide

example : verify (bitEncode (2, [[1]], 1), [true]) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.CenterStringEditDistance
