/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs

/-! # Split graph conversion: malformed inputs, boundary budgets and edge numbering -/

open Cslib.Complexity.Karp MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs Reduction

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec dominatingSetSplitGraphsDec :=
  satDec_polyManyOneRed_dominatingSetSplitGraphs

example : convert [true] = [] := rfl
example : convert (encodeKG 1 2 []) = [] := rfl
example : convert (encodeKG 0 2 [false, false]) = [] := rfl
example : convert noKG = bitEncode ((0, [], 1) : DominatingSetInstance) := rfl
example : convert (encodeKG 0 0 []) = bitEncode ((1, [], 1) : DominatingSetInstance) := rfl
example : convert (encodeKG 0 2 [false]) = yes := rfl
example : convert (encodeKG 0 2 [true]) = [] := rfl
example : convert (encodeKG 1 1 []) = yes := rfl

-- Pairs (0,2), (0,1), (1,2) are processed in reverse. Only true bits allocate vertices.
example : convert (encodeKG 1 3 [true, false, true]) =
    bitEncode ((5, [(2, 4), (0, 4), (0, 2), (0, 1), (2, 3), (1, 3), (1, 2)], 1) :
      DominatingSetInstance) := rfl
