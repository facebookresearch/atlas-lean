/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.HornCoreHardness

/-! # Tests for the reduction to HORN CORE -/

namespace MetaMathlibExt.Complexity.NPComplete.HornCore

open BitstringEncoding Cslib.Complexity.Karp

example : Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec hornCoreDec :=
  satDec_polyManyOneRed_hornCore

-- An empty graph with zero target admits the single empty assignment.
example : reduce (encodeKG 0 0 []) = bitEncode ((0, [[]], 1) : HornCoreInstance) := by decide

-- A missing pair bit is not an absent edge.
example : reduce (encodeKG 2 2 []) = [] := by decide

-- Both vertices can be selected in the edgeless graph.
example : reduce (encodeKG 2 2 [false]) = bitEncode ((2,
    [[false, false], [true, false], [false, true]], 3) : HornCoreInstance) := by decide

-- With an edge, the meet of the vertex rows is missing.
example : reduce (encodeKG 2 2 [true]) = bitEncode ((3,
    [[false, false, false], [true, false, true], [false, true, true]], 3) : HornCoreInstance) := by
  decide

end MetaMathlibExt.Complexity.NPComplete.HornCore
