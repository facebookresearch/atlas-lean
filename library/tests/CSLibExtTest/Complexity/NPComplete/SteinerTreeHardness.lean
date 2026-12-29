/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.SteinerTreeHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness

/-!
# The instance map and NP-hardness of STEINER TREE
-/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete SteinerTree
open Cslib.Complexity

example : PolyManyOneRed Cslib.CookLevin.satDec steinerTreeDec :=
  satDec_polyManyOneRed_steinerTree

example : NPHard steinerTreeDec :=
  NPHard.of_polyManyOneRed CookLevin.Hardness.satDec_npHard satDec_polyManyOneRed_steinerTree

-- One edge and the bound `1`: terminals `2` and `3`, the edge of weight `1`, the terminal edges
-- of weight `1`, and the budget `2`.
example : toSteinerInstance (2, [(0, 1)], 1) =
    (4, [(0, 1, 1), (2, 0, 1), (3, 1, 1), (2, 1, 1), (3, 0, 1)], [2, 3], 2) := rfl

-- One vertex and the bound `1`: one terminal edge and the budget `1`.
example : toSteinerInstance (1, [], 1) = (2, [(1, 0, 1)], [1], 1) := rfl

-- The bound `2` on a triangle gives terminal edges of weight `2` and the budget `7`.
example : (toSteinerInstance (3, [(0, 1), (1, 2), (0, 2)], 2)).2.2 = ([3, 4, 5], 7) := rfl

-- The bound `0`, no vertices, or an isolated vertex give the malformed instance.
example : toSteinerInstance (2, [(0, 1)], 0) = (0, [], [0], 0) := rfl
example : toSteinerInstance (0, [], 1) = (0, [], [0], 0) := rfl
example : toSteinerInstance (4, [(0, 1)], 2) = (0, [], [0], 0) := rfl

example : steinerTreeDec (bitEncode ((0, [], [0], 0) : SteinerTreeInstance)) = false :=
  steinerTreeDec_malformed

-- The decision is preserved on every bit string.
example (x : List Bool) : ConnectedDominatingSet.connectedDominatingSetDec x =
    steinerTreeDec (reduce x) :=
  reduce_correct x
