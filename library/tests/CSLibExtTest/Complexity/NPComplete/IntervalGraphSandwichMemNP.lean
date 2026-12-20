/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.IntervalGraphSandwichMemNP

/-!
# Tests for interval graph sandwich membership
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.IntervalGraphSandwich

example : intervalGraphSandwichDec ∈ Cslib.Complexity.NP := intervalGraphSandwich_mem_NP

-- The empty instance takes no rows, but neither a missing instance nor a broken row decodes.
example : verify (bitEncode ((0, [], []) : IntervalGraphSandwichInstance), []) = true := by
  simp only [verify, bitDecode_bitEncode]
  rfl

example : verify ([], []) = false := by decide

example : verify (bitEncode ((0, [], []) : IntervalGraphSandwichInstance), [true]) = false := by
  simp only [verify, bitDecode_bitEncode]
  rfl

-- The two required edges are allowed in reverse order. The three intervals meet at 1,
-- using the optional edge. No interval is supplied for any of the isolated vertices.
example : verify (bitEncode ((2 ^ 64, [(0, 1), (1, 2)], [(1, 0), (2, 1), (0, 2)]) :
    IntervalGraphSandwichInstance), bitEncode ([(0, 0, 1), (1, 1, 1), (2, 1, 2)] : List Row)) =
    true := by
  simp only [verify, bitDecode_bitEncode]
  decide

-- The same intersection is forbidden without the optional edge.
example : check 3 [(0, 1), (1, 2)] [(1, 0), (2, 1)] [(0, 0, 1), (1, 1, 1), (2, 1, 2)] =
    false := by decide

-- Missing, disjoint and reversed intervals cannot witness the required edge.
example : check 2 [(0, 1)] [(0, 1)] [(0, 0, 0)] = false := by decide
example : check 2 [(0, 1)] [(0, 1)] [(0, 0, 0), (1, 1, 1)] = false := by decide
example : check 2 [(0, 1)] [(0, 1)] [(0, 1, 0), (1, 0, 1)] = false := by decide

-- Every occurrence of a vertex must pass the pair checks; the last row misses vertex 1.
example : check 2 [(0, 1)] [(0, 1)] [(0, 0, 0), (1, 0, 0), (0, 1, 1)] = false := by decide

-- A required edge cannot be absent from the upper graph.
example : check 2 [(0, 1)] [] [(0, 0, 0), (1, 0, 0)] = false := by decide

-- An upper list must be simple and in range even when nothing is required.
example : check 2 [] [(0, 1), (1, 0)] [] = false := by decide
example : check 2 [] [(0, 1), (0, 1)] [] = false := by decide
example : check 2 [] [(0, 2)] [] = false := by decide
example : check 2 [] [(1, 1)] [] = false := by decide
