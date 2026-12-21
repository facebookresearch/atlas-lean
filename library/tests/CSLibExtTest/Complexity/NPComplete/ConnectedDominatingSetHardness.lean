/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.ConnectedDominatingSetHardness

/-! # The VERTEX COVER reduction on boundary cases and a two-edge graph -/

open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp
open MetaMathlibExt.Complexity.NPComplete.ConnectedDominatingSet

example : Cslib.Complexity.PolyManyOneRed vertexCoverDec connectedDominatingSetDec :=
  vertexCoverDec_polyManyOneRed_connectedDominatingSet

-- The empty graph has a size-zero cover. The output has a hub and one leaf.
example : reduceVC (encodeKG 0 0 []) =
    bitEncode ((2, [(0, 1)], 1) : ConnectedDominatingSetInstance) := by decide

-- The pair order is (0,2), (0,1), (1,2); only set bits generate incidence vertices.
example : reduceVC (encodeKG 1 3 [true, false, true]) =
    bitEncode ((7, [(3, 4), (0, 3), (1, 3), (2, 3), (0, 5), (2, 5), (1, 6), (2, 6)], 2) :
      ConnectedDominatingSetInstance) := by decide

-- The source cover size is exact: a bound larger than the graph is a no-instance.
example : reduceVC (encodeKG 2 1 []) = [] := by decide

-- Missing separator, truncated edge bits, and excess edge bits.
example : reduceVC [true, false, true] = [] := by decide
example : reduceVC (encodeKG 1 2 []) = [] := by decide
example : reduceVC (encodeKG 0 1 [false]) = [] := by decide
