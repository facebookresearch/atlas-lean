/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSet.Hardness

/-! # Tests for the VERTEX COVER to DOMINATING SET map -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.DominatingSet
open Cslib.Complexity.Karp

-- Missing second delimiter, short and long tables, and an impossible exact cover size.
example : coverToDomination [true, false, true] = [] := by decide
example : coverToDomination (encodeKG 1 2 []) = [] := by decide
example : coverToDomination (encodeKG 1 2 [true, false]) = [] := by decide
example : coverToDomination (encodeKG 2 1 []) = [] := by decide

-- Even an empty graph needs the hub and its leaf, with budget one.
example : coverToDomination (encodeKG 0 0 []) =
    bitEncode ((2, [(0, 1)], 1) : DominatingSetInstance) := by decide

-- Isolates are dominated by the hub, even with an empty cover.
example : coverToDomination (encodeKG 0 2 [false]) =
    bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 1) : DominatingSetInstance) := by decide

-- In encoding order the first and third bits name (0,2) and (1,2).
example : coverToDomination (encodeKG 1 3 [true, false, true]) =
    bitEncode ((7, [(0, 1), (0, 2), (0, 3), (0, 4), (2, 5), (4, 5), (3, 6), (4, 6)], 2) :
      DominatingSetInstance) := by decide

example : Cslib.Complexity.PolyManyOneRed vertexCoverDec dominatingSetDec :=
  vertexCoverDec_polyManyOneRed_dominatingSet
