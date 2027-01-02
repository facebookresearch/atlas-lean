/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.PowerDominatingSet

namespace MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet

open MetaMathlibExt.BitstringEncoding

example : Cslib.Complexity.NPComplete powerDominatingSetDec := powerDominatingSet_npComplete

private def accepts (i : PowerDominatingSetInstance) (c : Rows) : Bool :=
  verify (bitEncode i, bitEncode c)

-- Vertex 0 observes 1, then 1 propagates to 2. Ranks, not list order, govern propagation.
example : accepts (3, [(0, 1), (2, 1)], 1) [(2, 1), (1, 0)] = true := by decide
example : accepts (3, [(0, 1), (2, 1)], 1) [(2, 0), (1, 0)] = false := by decide
-- With two unobserved leaves neither can be the first to be observed.
example : accepts (4, [(0, 1), (1, 2), (1, 3)], 1) [(1, 0), (2, 1), (3, 2)] = false := by decide

-- Isolates cost budget but no certificate entries. A repeated label cannot save budget.
example : accepts (1048576, [], 1048576) [] = true := by decide
example : accepts (1048576, [], 1048575) [] = false := by decide
example : accepts (3, [(0, 1)], 1) [(1, 0), (1, 1)] = false := by decide
example : accepts (0, [], 1) [] = true := by decide
example : accepts (0, [], 0) [] = false := by decide
example : accepts (2, [(0, 1), (1, 0)], 2) [] = false := by decide
example : verify ([], []) = false := by decide
example : verify (bitEncode ((0, [], 1) : PowerDominatingSetInstance), [true]) = false := by decide

-- A single edge becomes a clique of four vertices, each pair of twins joined internally.
example : convert (bitEncode ((2, [(0, 1)], 1) : PowerDominatingSetInstance)) =
    bitEncode ((4, [(0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)], 1) :
      PowerDominatingSetInstance) := by decide
example : convert [] = [] := by decide

end MetaMathlibExt.Complexity.NPComplete.PowerDominatingSet
