/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.KStackerCraneMemNP

/-!
# K-STACKER CRANE verifier tests

Check the raw verifier, including an ambiguous traversal, the reverse of an undirected edge,
zero costs, unused cranes, and duplicate endpoint pairs with different binary spellings.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KStackerCrane

open MetaMathlibExt.BitstringEncoding (bitEncode delimit)

-- The directed arc and one orientation of the undirected edge coincide. The return move
-- uses the other orientation. More cranes are allowed than the certificate lists.
private abbrev shared : KStackerCraneInstance := ((2, [(0, 1, 0)], [(0, 1, 0)], 1), 0, 8)

private abbrev trip : Route := [(0, 0, 1, 0), (0, 1, 0, 0)]

example : verify (bitEncode shared, bitEncode [trip]) = true := by decide

-- The empty route fails to serve the arc, and one move alone does not return to the depot.
example : verify (bitEncode shared, bitEncode ([[]] : Certificate)) = false := by decide

example : verify (bitEncode shared, bitEncode ([[(0, 0, 1, 0)]] : Certificate)) = false := by
  decide

-- A false suffix cost, even one within the budget.
example : verify (bitEncode shared, bitEncode ([[(1, 0, 1, 0), (0, 1, 0, 0)]] : Certificate)) =
    false := by decide

-- The length bound applies to each cycle separately, not to their sum.
private abbrev split : KStackerCraneInstance :=
  ((3, [(0, 1, 1), (0, 2, 1)], [(1, 0, 0), (2, 0, 0)], 1), 0, 2)

private abbrev both : Certificate :=
  [[(1, 0, 1, 1), (0, 1, 0, 0)], [(1, 0, 2, 1), (0, 2, 0, 0)]]

example : verify (bitEncode split, bitEncode both) = true := by decide +kernel

example : verify (bitEncode ((split.1, 0, 1) : KStackerCraneInstance), bitEncode both) =
    false := by decide +kernel

-- The first payloads decode to the same number; weights do not distinguish endpoint pairs.
example : unique (delimit (delimit [false] ++ delimit [] ++ []) ++
    delimit (delimit [false, true] ++ delimit [] ++ [true])) = false := by decide

example : verify ([true], []) = false := by decide

example : kStackerCraneDec ∈ Cslib.Complexity.NP := kStackerCrane_mem_NP

end MetaMathlibExt.Complexity.NPComplete.KStackerCrane
